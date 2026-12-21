"""Exact check for the shared-first carrier constructions. Standard library only."""
from collections import Counter
from fractions import Fraction as F
import itertools as it
import json
import random

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def mm(A,B):
    return [[dot(row,col) for col in zip(*B)] for row in A]

def tr(rows):
    return list(map(list,zip(*rows)))

def carrier(m,c,half,p):
    rng=random.Random(1420+m*17+c+half)
    rows=[]
    channels=[[] for _ in range(m)]
    for k in range(c):
        a=[rng.randrange(1,p if p else 19) for _ in range(m)]
        o=len(rows)-1
        rows.extend(tuple(a[j] if s>>j&1 else 0 for j in range(m)) for s in range(1,1<<m))
        for h in range(m):
            inv=pow(a[h],-1,p) if p else F(1,a[h])
            bit=1<<h
            channels[h].append([(o+bit,inv)])
            for s in range(1,1<<m):
                if not s&bit:
                    channels[h].append([(o+s+bit,inv),(o+s,-inv)])
    if half:
        assert p!=2
        a=len(rows)
        rows.extend(tuple([1]+[(-1)**(s>>j&1) for j in range(m-1)]) for s in range(1<<(m-1)))
        inv=pow(2,-1,p) if p else F(1,2)
        for h in range(m):
            mask=((1<<(m-1))-1) if h==0 else 1<<(h-1)
            for s in range(1<<(m-1)):
                t=s^mask
                if s<t:
                    c0=inv if h==0 else inv*rows[a+s][h]
                    channels[h].append([(a+s,c0),(a+t,c0 if h==0 else -c0)])
    return rows,channels

def coefcheck(m,c,half,p,deleted=None):
    rows,channels=carrier(m,c,half,p)
    q=1<<(m-1)
    n=c*q+half*q//2
    if deleted is not None:
        assert not half and c==1
        if deleted==1:
            gone=[len(rows)-1]
        else:
            assert deleted==2
            A=(1<<(m//2))-1
            B=(2*q-1)^A
            gone=[A-1,B-1,A+B-1]
        n-=deleted
        for h,C in enumerate(channels):
            torn=[i for i,G in enumerate(C) if any(j in gone for j,_ in G)]
            retained=[G for i,G in enumerate(C) if i not in torn]
            if len(torn)==3:
                bit=1<<h
                X,Y=(A,B) if A&bit else (B,A)
                a=rows[bit-1][h]
                inv=pow(a,-1,p) if p else F(1,a)
                retained.append([(Y+bit-1,inv),(X-bit+Y-1,-inv),(X-bit-1,inv)])
            assert all(i not in gone for G in retained for i,_ in G)
            channels[h]=[[(i-sum(j<i for j in gone),w) for i,w in G] for G in retained]
        rows=[r for i,r in enumerate(rows) if i not in gone]
    assert all(len(C)==n for C in channels)
    assert len(rows)==(n*(2*q-1)+q-1)//q
    total=0
    nonzeros=0
    pair_blocks=0
    rng=random.Random(17091+m+c)
    mod=(lambda x:x%p) if p else (lambda x:x)
    for h,C in enumerate(channels):
        seen={}
        for i,E in enumerate(C):
            for slot,w in E:
                assert slot not in seen
                seen[slot]=(i,w)
        cs=Counter()
        for slot,(i,w) in seen.items():
            for j,r in enumerate(rows[slot]):
                if r:
                    cs[j,i,i]+=w*r
        cs={k:mod(v) for k,v in cs.items() if mod(v)}
        assert cs=={(h,i,i):1 for i in range(n)}
        total+=m*n*n
        nonzeros+=len(cs)
        if m<=5:
            X=[[[rng.randrange(-5,6) for _ in range(2)] for _ in range(2)] for _ in range(m)]
            Y=[[[rng.randrange(-5,6) for _ in range(2)] for _ in range(2)] for _ in range(n)]
            for i,E in enumerate(C):
                Z=[[0]*2 for _ in range(2)]
                for slot,w in E:
                    XE=[[dot(rows[slot],[X[j][op][ip] for j in range(m)]) for ip in range(2)] for op in range(2)]
                    ZE=mm(XE,Y[i])
                    for j,k in it.product(range(2),repeat=2):
                        Z[j][k]+=w*ZE[j][k]
                W=mm(X[h],Y[i])
                assert [[mod(j) for j in r] for r in Z]==[[mod(j) for j in r] for r in W]
                pair_blocks+=1
    restrictions=0
    if not half and deleted is None:
        for h in range(m):
            ops=Counter()
            for row in rows:
                a=row[:h]+row[h+1:]
                if not any(a):
                    continue
                fst=next(x for x in a if x)
                norm=tuple((x*pow(fst,-1,p))%p if p else F(x,fst) for x in a)
                ops[norm]+=1 if row[h] else -1
                restrictions+=1
            assert not any(ops.values())
    return total,nonzeros,pair_blocks,restrictions

def fwht(a):
    a=list(a)
    k=1
    while k<len(a):
        for j in range(0,len(a),2*k):
            for t in range(k):
                u,v=a[j+t],a[j+t+k]
                a[j+t],a[j+t+k]=u+v,u-v
        k*=2
    return a

def r2rank(xs):
    piv={}
    for x in xs:
        while x and x.bit_length() in piv:
            x^=piv[x.bit_length()]
        if x:
            piv[x.bit_length()]=x
    return len(piv)

def binary(m,c,k,seed):
    N=1<<m
    q=N//2
    rng=random.Random(seed)
    W=set([0])
    while len(W)<1<<k:
        z=rng.randrange(1,N)
        if z not in W:
            W.update([x^z for x in W])
    if not k:
        t=0
    else:
        t=q-(q>>k)
    n=c*q+t
    L=c*(2*q-1)+2*t
    orth={a for a in range(N) if all((a&u).bit_count()%2==0 for u in W)}
    vals=[0]+[c+(a not in orth) for a in range(1,N)]
    assert sum(vals)==L
    trace=fwht(vals)
    w=[(L-y)//2 for y in trace]
    assert w[0]==0
    assert all(w[x]==n+(q>>k)*(x in W) for x in range(1,N))
    e=[0]+[x-n for x in w[1:]]
    inv=fwht(e)
    assert all((n-inv[a])%q==0 and (n-inv[a])//q==vals[a] for a in range(1,N))
    probes=0
    for h in range(m):
        bit=1<<h
        if all(not x&bit for x in W):
            continue
        x=next(x for x in range(bit,N) if x&bit and x not in W)
        assert w[x]==n
        src=Counter()
        tgt=Counter()
        for a in range(1,N):
            b=a&~bit
            if (a&x).bit_count()%2:
                if b:
                    tgt[b]+=vals[a]
            else:
                src[b]+=vals[a]
        assert sum(src.values())==sum(tgt.values())+1
        exc=list((src-tgt).elements())
        assert len(exc)==q>>k
        assert r2rank(exc)==m-k
        assert (r2rank(exc)<=2)==(t in (q-2,q-1))
        probes+=1
    return N-1,probes

def compression():
    P=[[1,0,-1],[0,1,-1]]
    Q=[[F(5,2),-4],[F(3,2),-3],[F(3,2),-4]]
    assert mm(P,Q)==[[1,0],[0,1]]
    U=mm(P,[[j*x for x in r] for j,r in enumerate(Q)])
    # eigenvectors computed by solving (U−lambda I); use raw exact validation.
    S=[]
    for ev in [-1,3]:
        S.append([U[0][1],ev-U[0][0]])
    S=tr(S)
    ds=S[0][0]*S[1][1]-S[0][1]*S[1][0]
    Si=[[S[1][1]/ds,-S[0][1]/ds],[-S[1][0]/ds,S[0][0]/ds]]
    assert mm(Si,mm(U,S))==[[-1,0],[0,3]]
    P=mm(Si,P)
    Q=mm(Q,S)
    P=[r+[0] for r in P]+[[0,0,0,1]]
    Q=[r+[0] for r in Q]+[[0,0,1]]
    src=[[1,0,0],[1,1,0],[1,2,0],[1,0,1]]
    tgt=[[1,-1,0],[1,3,0],[1,0,1]]
    checks=0
    for k in range(3):
        A=mm(P,[[u[k]*x for x in row] for u,row in zip(src,Q)])
        assert A==[[u[k] if i==j else 0 for j in range(3)] for i,u in enumerate(tgt)]
        checks+=9
    return checks,tuple(src[0]),tuple(tgt[-1])

cases=[coefcheck(m,c,half,p) for m in range(2,9) for c in range(3)
       for half in range(2) if c or half for p in (0,2,3,5,97) if not (half and p==2)]
cases += [coefcheck(m,1,0,p,deleted=gone) for m in range(3,10) for p in (0,2,3,7)
          for gone in (1,2)]
bins=[binary(m,c,k,109*m+c+117*k+j) for m in range(3,11) for c in (0,2,17)
      for k in range(m) for j in range(4)]
print(json.dumps({
    'carrier_cases':len(cases),
    'brent_coefficients':sum(x[0] for x in cases),
    'brent_nonzero':sum(x[1] for x in cases),
    'ordered_block_outputs':sum(x[2] for x in cases),
    'normalized_projection_restrictions':sum(x[3] for x in cases),
    'binary_cases':len(bins),
    'binary_weights_and_inversions':sum(x[0] for x in bins),
    'binary_projective_span_cases':sum(x[1] for x in bins),
    'one_excess_compression':compression(),
},indent=2,sort_keys=True))
