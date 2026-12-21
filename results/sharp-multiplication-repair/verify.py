"""Exact finite checks for pair-wire mask coverage and clipped weights."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod
import hashlib
import json
import random

def dense_support(m,s,t):
    return Counter({(a*s+i,i*t+j,a*t+j):1
                    for a,i,j in product(range(m),range(s),range(t))})

def compress(M):
    rows=sorted({i for i,j in M})
    cols=sorted({j for i,j in M})
    R={v:i for i,v in enumerate(rows)}
    C={v:j for j,v in enumerate(cols)}
    return len(rows),len(cols),{(R[i],C[j]) for i,j in M}

def bucket(M,axis):
    M0=M if axis==1 else {(j,i) for i,j in M}
    d=Counter(i for i,j in M0)
    b=Counter()
    for i,j in M0:b[d[i].bit_length()-1]+=1
    target=max(b,key=lambda h:(b[h],-h))
    keep={(i,j) for i,j in M0 if d[i].bit_length()-1==target}
    assert len(keep)*max(d.values()).bit_length()>=len(M0)
    return compress(keep if axis==1 else {(j,i) for i,j in keep})

def find_cover(M,s,t,axis):
    n=t if axis==1 else s
    d=Counter((i if axis==1 else j) for i,j in M)
    delta=min(d.values())
    U={(i,j) for i,j in product(range(s),range(t))}
    def apply(P,i,j):
        return (i,P[j]) if axis==1 else (P[i],j)
    polys=list(permutations(range(n)))
    cover=[]
    used={}
    while U:
        P=max(polys,key=lambda W:sum(apply(W,i,j) in U for i,j in M))
        actual=sum(apply(P,i,j) in U for i,j in M)
        assert actual*n>=delta*len(U) and actual>0
        for i,j in sorted(M):
            e=apply(P,i,j)
            if e in U:
                used[e]=(len(cover),i,j)
                U.remove(e)
        cover.append(P)
    bound=0
    lhs=s*t
    rhs=1
    while lhs>=rhs:
        lhs*=n-delta
        rhs*=n
        bound+=1
    assert len(cover)<=bound
    return cover,used

def verify_cover(M,m,axis):
    s,t,M=bucket(M,axis)
    cover,used=find_cover(M,s,t,axis)
    # Write the four maps on their native dimensions. On the shared
    # side there is no l coordinate; the chosen right variables map
    # exactly one available masked wire per desired (i,j).
    b_map={(h,i,j):i0*t+j0 for (i0,j0),(h,i,j) in used.items()}
    c_map={(h,a,j):a*t+P[j] for h,P in enumerate(cover) if axis==1
                             for a,j in product(range(m),range(t))}
    a_map={(h,a,i):a*s+P[i] for h,P in enumerate(cover) if axis==0
                             for a,i in product(range(m),range(s))}
    got=Counter()
    for h,a,(i,j) in product(range(len(cover)),range(m),sorted(M)):
        b=b_map.get((h,i,j))
        if b is None:
            continue
        aa=a*s+i if axis==1 else a_map[h,a,i]
        cc=c_map[h,a,j] if axis==1 else a*t+j
        got[aa,b,cc]+=1
    assert got==dense_support(m,s,t)
    return dict(shape=[m,s,t],covers=len(cover),bucket_size=len(M),axis=axis,
                coefficient_positions=m*m*s*s*t*t)

def scan_covers():
    rng=random.Random(7315)
    trials=[]
    all33=list(product(range(3),repeat=2))
    for w in range(1,1<<9):
        M={e for h,e in enumerate(all33) if w>>h&1}
        for axis in (0,1):
            trials.append(verify_cover(M,2,axis))
    for s,t in [(4,5),(5,4),(5,5)]:
        for sparsity in (2,3,5):
            for j in range(8):
                M={(i,j) for i,j in product(range(s),range(t))
                     if rng.randrange(sparsity)==0}
                if not M:
                    M={(0,0)}
                for axis in (0,1):
                    trials.append(verify_cover(M,3,axis))
    canonical=json.dumps(trials,sort_keys=True).encode()
    return dict(tests=len(trials),all_ordered_coefficients=sum(t['coefficient_positions'] for t in trials),
                maximal_cover=max(t['covers'] for t in trials),sha256=hashlib.sha256(canonical).hexdigest())

def multi(ix,base):
    value=0
    for i in ix:
        value=value*base+i
    return value

def verify_torus(m,d,p,B,h):
    # B entries in ascending physical weights. These are independent
    # echelon columns with pivot value one and other pivots zero.
    pivots=[min(v) for v in B]
    assert len(set(pivots))==len(B)
    assert all(v[piv]==1 and all(P not in v for P in pivots if P!=piv)
               for v,piv in zip(B,pivots))
    z=max(pivots)
    # One elementary product is A_(a,i) times the linear form for
    # H-coordinate (i,j). Distribute row powers to A, column powers
    # to the decoder, and the cleared inverse pivot powers to B.
    tape=[]
    for a,i,j in product(range(m),range(d),range(p)):
        dest=i*p+j
        for b,v in enumerate(B):
            c=v.get(dest,0)
            if c:
                tape.append((a,i,j,b,c,i*p,j,z-pivots[b]))
    cmp=Counter()
    all_nonneg=0
    for seq in product(tape,repeat=h):
        a,i,j,b,c,wa,wc,wb=zip(*seq)
        power=sum(wa)+sum(wc)+sum(wb)-h*z
        assert power>=0
        if power==0:
            k=multi(a,m)*d**h+multi(i,d)
            l=multi(b,len(B))
            q=multi(a,m)*p**h+multi(j,p)
            cmp[k,l,q]+=prod(c)
        all_nonneg+=1
    wanted=Counter()
    for a,b in product(range(m**h),product(range(len(B)),repeat=h)):
        ij=[divmod(pivots[j],p) for j in b]
        i,j=zip(*ij)
        wanted[a*d**h+multi(i,d),multi(b,len(B)), a*p**h+multi(j,p)]+=1
    assert cmp==wanted
    return dict(shape=[m,d,p],power=h,blind=len(B),monomials_processed=all_nonneg,
                exact_leading_support=len(wanted))

def spec(a,b,c):
    dims=(a,b,c)
    order=sorted(range(3),key=lambda i:(-dims[i],i))
    x,y,z=(dims[i] for i in order)
    if z*(x+y)<=x*y:
        w=[Q(0)]*3
        w[order[0]]=w[order[1]]=Q(1)
        return x+y,w
    S=x*y+x*z+y*z
    P=x*y*z
    G=[S-2*P/v for v in dims]
    assert all(g>0 for g in G)
    rays=[1/g for g in G]
    total=sum(rays)
    price=total-1/sum(G)
    w=[(total-r)/price for r in rays]
    out=S*S/(4*P)
    assert sum(wi*di for wi,di in zip(w,dims))==out
    return out,w

def scan_prices():
    C=0; D=Counter()
    for ai,bi,ci in product(range(13),repeat=3):
        a,b,c=map(lambda x:Q(x,4),(ai,bi,ci))
        for hi in range(bi+ci+1):
            h=Q(hi,4)
            if h==0:
                continue
            x=max(max(0,h-c),min(h/2,min(b,h)))
            y=h-x
            assert 0<=x<=b and 0<=y<=c and x+y==h
            f,(u,v,w)=spec(a,x,y)
            if x>y:
                assert y==c and v>=w
                assert f==a*u+h*v+c*(w-v)
                D['column_cover']+=1
            elif y>x:
                assert x==b and w>=v
                assert f==a*u+h*w+b*(v-w)
                D['row_cover']+=1
            else:
                assert v==w and f==a*u+h*v
                D['symmetric']+=1
            C+=1
    for k in range(33):
        alpha=Q(k,16)
        f,w=spec(Q(1),alpha/2,alpha/2)
        assert f==1+alpha/2+alpha*alpha/16
        if alpha:
            assert w==[1-alpha*alpha/16,Q(1,2)+alpha/8,Q(1,2)+alpha/8]
    return dict(clipped_cases=C,branches=dict(D),squares=33)

def test_repair(m,d,p,A,B):
    mon=Counter()
    hiA={(a,i) for a,i in A}
    hiB={(i,j) for i,j in B}
    for a,i,j in product(range(m),range(d),range(p)):
        if (i,j) in hiB:
            mon[a*d+i,i*p+j,a*p+j]+=1
        if (a,i) in hiA and (i,j) not in hiB:
            mon[a*d+i,i*p+j,a*p+j]+=1
    want=Counter({(a*d+i,i*p+j,a*p+j):1
                  for a,i,j in product(range(m),range(d),range(p))
                  if (a,i) in hiA or (i,j) in hiB})
    assert mon==want
    return dict(shape=[m,d,p],blind=[len(A),len(B)],retained_products=len(want),
                exact_coefficients=(m*d)*(d*p)*(m*p))


def verify_catalyst(m,M,L):
    s,t,M=bucket(M,1)
    cover,warehouse=find_cover(M,s,t,1)
    if len(cover)>t:
        cover=[tuple((j+h)%t for j in range(t)) for h in range(t)]
        warehouse={}
        for h,P in enumerate(cover):
            for i,j in sorted(M):
                warehouse.setdefault((i,P[j]),(h,i,j))
    q=len(cover)
    assert len(warehouse)==s*t and 1<=q<=t and q*len(M)>=s*t
    u=t//q
    assert 1<=u and Q(s*t,2*q)<=s*u<=len(M)
    got=Counter()
    scanned=0
    for start in range(q):
        for source in product(product(range(m),sorted(M)),repeat=L):
            a,i,jShort=[],[],[]
            w=start
            scanned+=1
            for a0,(i0,j0) in source:
                j1=cover[w][j0]
                if j1>=q*u or warehouse[i0,j1]!=(w,i0,j0):
                    break
                a.append(a0)
                i.append(i0)
                jShort.append(j1//q)
                w=j1%q
            else:
                aa,ii,jj=tuple(a),tuple(i),tuple(jShort)
                got[(aa,ii),(ii,jj,w),(aa,jj,w)]+=1
    want=Counter()
    for A,I,J,w in product(product(range(m),repeat=L),
                           product(range(s),repeat=L),
                           product(range(u),repeat=L),range(q)):
        want[(A,I),(I,J,w),(A,J,w)]=1
    assert got==want
    return dict(source=[m,s,t],copies=L,mask_size=len(M),returned_wire=q,
                target=[m,s,u],source_monomials_scanned=scanned,
                expected_nonzero=len(want),
                all_ordered_coefficients=(m*s)**L*(s*u)**L*(m*u)**L*q*q)

def scan_catalysts():
    ans=[]
    for L in (1,2,3):
        ans += [
            verify_catalyst(2,{(0,0),(1,1)},L),
            verify_catalyst(2,{(0,0),(0,1),(1,2),(1,3),(2,0),(2,2)},L),
            verify_catalyst(2,{(0,0),(1,1),(1,3),(2,2),(2,4),(3,3),(3,5)},L),
        ]
    assert any(a['returned_wire']>=3 for a in ans)
    assert any(a['copies']>=3 and a['target'][2]>=2 for a in ans)
    return ans

print(json.dumps(dict(
    pair_wires=scan_covers(),
    exact_catalysts=scan_catalysts(),
    torus=[verify_torus(2,2,3,[{0:1,2:-1,3:2},{1:1,2:3,4:-2}],2),
           verify_torus(2,3,2,[{0:1,3:-2},{2:1,3:1,5:-1},{4:1,5:3}],3),
           verify_torus(3,3,4,[{1:1,2:-1,6:3},{4:1,7:-1,11:2},{8:1,9:1}],2)],
    spectral_arithmetic=scan_prices(),
    rectangular_repairs=[
        test_repair(6,4,4,list(product(range(3),range(2))),list(product(range(1,4),range(2)))),
        test_repair(4,2,8,list(product(range(2),range(2))),list(product(range(2),range(5))))]),
    sort_keys=True))

