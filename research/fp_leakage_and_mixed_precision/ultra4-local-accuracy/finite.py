"""Generate and independently check dyadic witnesses for rounded matrix-product DAGs."""
from collections import Counter
from fractions import Fraction as Q
import gzip, hashlib, itertools, json, math, random, runpy, sys
from pathlib import Path
P = Path(__file__).resolve().parent
load = runpy.run_path(str(P.parent/'ultra4-leakage'/'replay.py'))['load']
BR = P.parent/'astra-A'/'FMM-A257-native313-ternary-add-only-DAG.json'
PREC_MIN, PREC_MAX = 11, 24

def linear_stage(M):
    n=len(M[0]); G=[]; O=[]
    for row in M:
        assert all(x in (-1,0,1) for x in row)
        q=[(i+1)*v for i,v in enumerate(row) if v]
        while len(q)>1:
            qp=[]
            for j in range(0,len(q),2):
                if j+1==len(q):qp.append(q[j]);continue
                G.append(q[j:j+2]);qp.append(n+len(G))
            q=qp
        O.append(q[0] if q else 0)
    return n,G,O

def load_programs():
    for name,T,shape in load():
        if name not in ('Strassen','A255 ternary 313','Phase-controller ternary 313'):continue
        U,V,W=T
        yield name+' balanced direct',shape,[linear_stage(M) for M in (U,V,list(zip(*W)))]
    raw=BR.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='27ffc7ba5e888df90b3e455a95183f0ee41f6c981aa12a52b4c1e980a883fae2'
    obj=json.loads(raw)['schemes'][1]['stages']
    r=[(v['source_inputs'],v['gates_signed_binary_adds'],v['outputs_signed_refs']) for v in obj]
    assert [len(g) for n,g,o in r]==[401,457,615]
    yield 'A257 shared 1473-add DAG',(7,7,9),r

def nbits(a):
    if not a:return 0
    a=abs(a)
    return (a//(a&-a)).bit_length()

def affine(stage, background, inputs, masked):
    """Output exact vectors in active coordinates; in masked mode also check integer baselines."""
    n,G,O=stage; d=len(inputs)
    assert n==len(background)
    C=[0]+background[:]; index={a:j for j,a in enumerate(inputs)}
    D=[[0]*d]+[[int(index.get(a,-1)==j) for j in range(d)] for a in range(n)]
    for a,b in G:
        sa=1 if a>=0 else -1; sb=1 if b>=0 else -1
        g=sa*C[abs(a)]+sb*C[abs(b)]
        if masked:assert nbits(g)<=PREC_MIN
        C.append(g)
        D.append([0]*d if masked and g else [sa*x+sb*y for x,y in zip(D[abs(a)],D[abs(b)])])
    return ([(-1 if a<0 else 1)*C[abs(a)] for a in O],
            [[(-1 if a<0 else 1)*x for x in D[abs(a)]] for a in O])

def kernel(R,n):
    A=[list(map(Q,v)) for v in R]; J=[]; k=0
    for j in range(n):
        i=next((x for x in range(k,len(A)) if A[x][j]),None)
        if i is None:continue
        A[i],A[k]=A[k],A[i]
        h=A[k][j]; A[k]=[v/h for v in A[k]]
        for x in range(len(A)):
            if x!=k:
                h=A[x][j]; A[x]=[u-h*v for u,v in zip(A[x],A[k])]
        J.append(j); k+=1
    cand=[]
    for f in set(range(n))-set(J):
        y=[Q(0)]*n;y[f]=Q(1)
        for k,j in enumerate(J):y[j]=-A[k][f]
        d=math.lcm(*(v.denominator for v in y)); y=[int(d*v) for v in y]
        assert all(sum(a*b for a,b in zip(row,y))==0 for row in R)
        cand.append(y)
    return min(cand,key=lambda y:(max(map(abs,y)),sum(map(abs,y)),y)) if cand else None

def exact_encoder(st, base, direction, q):
    """Certified actual encoder against every p in [11,24], no ties in projected traces."""
    n,G,O=st; C=[0]+base[:]; D=[0]+direction[:]
    assert all(nbits(v)<=PREC_MIN for v in C+D)
    for a,b in G:
        sa=1 if a>=0 else -1; sb=1 if b>=0 else -1
        c=sa*C[abs(a)]+sb*C[abs(b)];d=sa*D[abs(a)]+sb*D[abs(b)]
        if c:
            assert nbits(c)<=PREC_MIN and abs(d)*2**(PREC_MAX+2)<2**q
            d=0
        else:assert nbits(d)<=PREC_MIN
        C.append(c);D.append(d)
    return [((-1 if a<0 else 1)*C[abs(a)],(-1 if a<0 else 1)*D[abs(a)]) for a in O]

def dependency(stage, idx):
    n,G,O=stage; I=set(); L=[abs(O[idx])]
    while L:
        a=L.pop()
        if not a or a in I:continue
        I.add(a)
        if a>n:L.extend(map(abs,G[a-n-1]))
    return I, {a-1 for a in I if a<=n}

def full_program_range(prog,A,B,q):
    # Every input, exact gate argument and stored value is a multiple of t
    # (both encoders) or t^2 (product and decoder). Rounding a multiple of
    # such a power of two returns a multiple until an exponent edge occurs.
    # Bound absolute values before and after each gate across all precisions.
    big=0
    def bound(stage,start):
        nonlocal big
        n,G,O=stage; Z=[0]+start[:]
        assert n==len(start)
        for a,b in G:Z.append(2*(Z[abs(a)]+Z[abs(b)]))
        big=max(big,max(Z))
        return [Z[abs(x)] for x in O]
    a=bound(prog[0],[max(1,abs(x)) for x in A])
    b=bound(prog[1],[max(1,abs(x)) for x in B])
    c=[2*x*y for x,y in zip(a,b)]
    bound(prog[2],c)
    assert big<2**126 and 2*q<=126

def uniform_witness(shape,prog,g,baseA,baseB,Y,q):
    m,n,p=shape;k,i=divmod(g,m); U,V,W=prog
    I,R=dependency(W,g)
    j=max(range(n),key=lambda j:abs(Y[j]))
    assert max(map(abs,Y))<2**q
    full_program_range(prog,baseA,baseB,q)
    assert 0<abs(Y[j]) and 2*abs(Y[j])<2**q
    a=[int(s==i*n+j) for s in range(m*n)]
    b=[Y[s//p] if s%p==k else 0 for s in range(n*p)]
    l=exact_encoder(U,baseA,a,q); r=exact_encoder(V,baseB,b,q)
    C=[0];D=[0]
    for h,((a0,a1),(b0,b1)) in enumerate(zip(l,r)):
        if h in R:assert a1*b1==0  # no degree-two term reaches the output
        C.append(2*abs(a0*b0)); D.append(2*abs(a0*b1+a1*b0))
    largest_float_bound=max(C+D)
    for z,(u,v) in enumerate(W[1],1):
        if W[0]+z not in I:C.append(0);D.append(0);continue
        c=C[abs(u)]+C[abs(v)]; d=D[abs(u)]+D[abs(v)]
        assert d*2**(PREC_MAX+2)<2**q
        C.append(2*c);D.append(2*d)
        largest_float_bound=max(largest_float_bound,2*c,2*d)
    # A float with integral coefficients times 1 or t remains normal. The full
    # program, including unrelated degree-2 paths, is separately range-checked.
    assert largest_float_bound.bit_length()<127 and 2*q<126
    return j,largest_float_bound

def round_scaled(x, p, implicit):
    """Integer oracle; one round at the gate, with a conservative binary32 range check."""
    if not x:return 0
    s=1 if x>0 else -1
    x=abs(x); B=x.bit_length()
    assert -126<=B-1-implicit<=126
    e=max(B-p,0)
    if not e:return s*x
    v,rest=divmod(x,1<<e)
    return s*(v+(rest*2>1<<e or rest*2==1<<e and bool(v&1)))<<e

def run_numeric(stage,X,implicit,choose):
    n,G,O=stage; Z=[0]+X[:]
    def take(a):return (-1 if a<0 else 1)*Z[abs(a)]
    for a,b in G:Z.append(round_scaled(take(a)+take(b),choose(),implicit))
    return [take(a) for a in O]

def calc_witness(prog,shape,g,baseA,baseB,Y,q,choose):
    m,n,p=shape;k,i=divmod(g,m); U,V,W=prog
    j=max(range(n),key=lambda j:abs(Y[j]))
    AA=[a*2**q+int(h==i*n+j) for h,a in enumerate(baseA)]
    BB=[b*2**q+(Y[h//p] if h%p==k else 0) for h,b in enumerate(baseB)]
    assert all(nbits(v)<=PREC_MIN for v in AA+BB)
    l=run_numeric(U,AA,q,choose);r=run_numeric(V,BB,q,choose)
    Z=[round_scaled(a*b,choose(),2*q) for a,b in zip(l,r)]
    ans=run_numeric(W,Z,2*q,choose)
    target=sum(AA[i*n+h]*BB[h*p+k] for h in range(n))
    assert target==Y[j]!=0
    assert abs(ans[g]-target)>=abs(target)
    return ans[g]

def attempt(prog,shape,g,rr):
    m,n,p=shape;k,i=divmod(g,m); U,V,W=prog
    _,R=dependency(W,g)
    left=list(range(i*n,i*n+n)); right=list(range(k,n*p,p))
    L0=affine(U,[0]*(m*n),list(range(m*n)),False)[1]
    R0=affine(V,[0]*(n*p),list(range(n*p)),False)[1]
    LL=[all(not x or h in left for h,x in enumerate(v)) for v in L0]
    RR=[all(not x or h in right for h,x in enumerate(v)) for v in R0]
    pure={h for h in R if LL[h] and RR[h]}
    if len(pure)>=n:return {'pure':len(pure)}
    for tries in range(1000):
        A=[rr.randint(-23,23) if a not in left else 0 for a in range(m*n)]
        B=[rr.randint(-23,23) if b not in right else 0 for b in range(n*p)]
        c=affine(U,A,left,True)[0]
        d,T=affine(V,B,right,True)
        if {s for s in R if c[s]==0 and d[s]==0}!=pure:continue
        Y=kernel([T[j] for j in sorted(pure)],n)
        assert Y
        for q in range(28,63):
            try:j,b=uniform_witness(shape,prog,g,A,B,Y,q);break
            except AssertionError:pass
        else:continue
        res=[calc_witness(prog,shape,g,A,B,Y,q,lambda p=p:p) for p in (PREC_MIN,PREC_MAX)]
        return dict(pure=len(pure),a=A,b=B,y=Y,q=q,out=res,largest_bound=b)
    raise RuntimeError(f'no witness at {g}')

def verify(name,shape,prog,results):
    m,n,p=shape
    U,V,W=prog
    assert len(results)==m*p
    L=affine(U,[0]*(m*n),list(range(m*n)),False)[1]
    R=affine(V,[0]*(n*p),list(range(n*p)),False)[1]
    C=affine(W,[0]*len(L),list(range(len(L))),False)[1]
    coeff=Counter()
    for l,r,c in zip(L,R,zip(*C)):
        for (i,u),(j,v),(k,w) in itertools.product(*[[(h,x) for h,x in enumerate(z) if x] for z in (l,r,c)]):
            coeff[(i,j,k)]+=u*v*w
    for i,j,k in itertools.product(range(m),range(n),range(p)):coeff[(i*n+j,j*p+k,k*m+i)]-=1
    assert not any(coeff.values())
    rr=random.Random(606)
    for g,d in enumerate(results):
        k,i=divmod(g,m); _,used=dependency(W,g)
        pure=sum(all(j//n==i or not x for j,x in enumerate(L[s])) and all(j%p==k or not x for j,x in enumerate(R[s])) for s in used)
        assert pure==d['pure']
        if 'y' not in d:assert pure>=n;continue
        A,B,Y,q=(d[x] for x in 'abyq')
        assert all(A[i*n+j]==0 and B[j*p+k]==0 for j in range(n))
        j,b=uniform_witness(shape,prog,g,A,B,Y,q)
        assert b==d['largest_bound']
        outs=[calc_witness(prog,shape,g,A,B,Y,q,lambda p=p:p) for p in (PREC_MIN,PREC_MAX)]
        assert outs==d['out']
        # A separate exact-product/exact-decoder check, with no decoder
        # cancellation hidden by a rounded gate. Algebraic output row C[g]
        # is evaluated on actual rounded mixed-format encoder outputs.
        for prec in (PREC_MIN,PREC_MAX):
            a=[v*2**q+int(h==i*n+j) for h,v in enumerate(A)]
            b=[v*2**q+(Y[h//p] if h%p==k else 0) for h,v in enumerate(B)]
            ar=run_numeric(U,a,q,lambda:prec)
            br=run_numeric(V,b,q,lambda:prec)
            ex=sum(w*x*y for w,x,y in zip(C[g],ar,br))
            assert ex%(2**q)==0 and abs(ex-Y[j])>=abs(Y[j])
        for _ in range(3):calc_witness(prog,shape,g,A,B,Y,q,lambda:rr.randint(PREC_MIN,PREC_MAX))
    tests=[d for d in results if 'out' in d]
    print(name,len(tests),'/',m*p,'counts',dict(sorted(Counter(d['pure'] for d in results).items())),
          'binary11/24 exact zeros',*[sum(d['out'][a]==0 for d in tests) for a in range(2)],
          'scale exponents',min(d['q'] for d in tests),max(d['q'] for d in tests),flush=True)

def main():
    loc=P/'finite.json.gz'
    ans=json.loads(gzip.decompress(loc.read_bytes())) if '--verify' in sys.argv else {}
    progdict={}
    for name,shape,prog in load_programs():
        rr=random.Random(3405324)
        if name not in ans:ans[name]=[attempt(prog,shape,g,rr) for g in range(shape[0]*shape[2])]
        verify(name,shape,prog,ans[name])
        progdict[name]=[shape,prog]
    if '--verify' not in sys.argv:
        loc.write_bytes(gzip.compress(json.dumps(ans,separators=(',',':')).encode(),mtime=0))
        (P/'circuits.json.gz').write_bytes(gzip.compress(json.dumps(progdict,separators=(',',':')).encode(),mtime=0))

if __name__=='__main__':main()
