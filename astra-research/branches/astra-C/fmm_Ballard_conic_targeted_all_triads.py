"""Fixed-rank exchanges of 3 x 2 x 2 blocks, in an exact rational contact search."""
from fractions import Fraction as Q
from pathlib import Path
import math,sys,argparse,json,itertools,functools,random
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--width',type=int,default=80)
P.add_argument('--depth',type=int,default=3);P.add_argument('--seed',type=int,default=286)
P.add_argument('--max-per-triad',type=int,default=80);P.add_argument('--with-flips',action='store_true')
a=P.parse_args()
sys.argv=[__file__,'--out',a.out,'--hbits','26']
from fmm_Ballard_mixed_targeted_rational_flip_beam import term,morph,merge,plus,norm,movers,profile,cert,output,hsize
rng=random.Random(a.seed)
def d3(M):
    q,r,s=M
    return q[0]*(r[1]*s[2]-r[2]*s[1])+q[1]*(r[2]*s[0]-r[0]*s[2])+q[2]*(r[0]*s[1]-r[1]*s[0])
def inv3(M):
    d=d3(M)
    if not d:return
    q=[]
    for i in range(3):
        q.append(tuple((M[(j+1)%3][(i+1)%3]*M[(j+2)%3][(i+2)%3]-
                       M[(j+2)%3][(i+1)%3]*M[(j+1)%3][(i+2)%3])/d for j in range(3)))
    return tuple(q)
def det2(M):return M[0]*M[3]-M[1]*M[2]
def outer(U,V):return tuple(u*v for u in U for v in V)
def bfac(P):
    h=norm(P[:2])
    if h is None:return (Q(0),Q(1)),P[2:]
    i=next(i for i,v in enumerate(P[:2]) if v)
    return (P[i],P[2+i]),tuple(v/P[i] for v in P[:2])
def bfac_check(P):
    U,V=bfac(P)
    assert outer(U,V)==P
    return U,V
@functools.lru_cache(maxsize=50000)
def coords3(T,H):
    # Solve exact rank-3 coordinate membership.
    for pqr in itertools.combinations(range(9),3):
        U=inv3(tuple(tuple(r[i] for r in T) for i in pqr))
        if U:
            z=tuple(sum(u*H[i] for u,i in zip(s,pqr)) for s in U)
            if all(sum(u*r[i] for u,r in zip(z,T))==H[i] for i in range(9)):return z
            return
import numpy as np
TRIADS=np.asarray(list(itertools.combinations(range(23),3)),dtype=np.int64)
PRIME=65521
def choices(S):
    score=np.zeros(len(TRIADS),dtype=np.int8)
    for m in range(3):
        F=np.asarray([[f.numerator*pow(f.denominator,-1,PRIME)%PRIME for f in t[0][m]] for t in S],dtype=np.int64)
        G=F@F.T%PRIME
        H=G[TRIADS[:,:,None],TRIADS[:,None,:]]
        a,b,c=H[:,0,0],H[:,1,1],H[:,2,2];d,e,f=H[:,0,1],H[:,0,2],H[:,1,2]
        det=(a*b*c+2*d*e*f-a*f*f-b*e*e-c*d*d)%PRIME
        score+=(det==0)
    for row in TRIADS[score>=2]:
        J=tuple(int(j) for j in row);D=[]
        for m in range(3):
            f=[S[i][0][m] for i in J]
            q=next((x for x in f[1:] if x!=f[0]),None)
            if q is None:D.append(1)
            else:D.append(2 if all(morph(f[0],q,x) is not None for x in f) else 3)
        if sorted(D)==[2,2,3]:
            yield J,D.index(3)
def setup(S,J,z):
    r=(z+1)%3;s=(z+2)%3
    F=[[S[k][0][h] for k in J] for h in (z,r,s)]
    A=tuple(tuple(w*q for w in v) for v,q in zip(F[0],(S[k][1] for k in J)))
    B=(F[1][0],next(f for f in F[1][1:] if f!=F[1][0]))
    C=(F[2][0],next(f for f in F[2][1:] if f!=F[2][0]))
    E=[outer(morph(*B,b),morph(*C,c)) for b,c in zip(F[1],F[2])]
    P0=tuple(tuple(u[j] for u in E) for j in range(4))
    h=tuple((-1)**i*d3(tuple(P0[j] for j in range(4) if j!=i)) for i in range(4))
    assert any(h)
    idx=next(q for q in itertools.combinations(range(4),3) if d3(tuple(P0[i] for i in q)))
    L=inv3(tuple(P0[i] for i in idx))
    return A,B,C,P0,h,idx,L
def replace(S,J,z,A,B,C,idx,L,pairs):
    R=[outer(*u) for u in pairs]
    V=[tuple(sum(L[i][k]*r[j] for k,j in enumerate(idx)) for i in range(3)) for r in R]
    G=tuple(tuple(v[i] for v in V) for i in range(3))
    W=inv3(G)
    if W is None:return
    U=[]
    for q,(b,c) in zip(W,pairs):
        x=tuple(sum(u*r[j] for u,r in zip(q,A)) for j in range(9))
        r=plus(*B,*b);s=plus(*C,*c)
        F=[None]*3;F[z]=x;F[(z+1)%3]=r;F[(z+2)%3]=s
        T=term(F)
        if T is None or hsize(T)>25:return
        U.append(T)
    return tuple(sorted([q for i,q in enumerate(S) if i not in J]+U))
def square(q):
    if q<0:return
    x=math.isqrt(q.numerator);y=math.isqrt(q.denominator)
    if x*x==q.numerator and y*y==q.denominator:return Q(x,y)
def hyperker(p,P0):
    i=next(i for i,v in enumerate(p) if v)
    U=[]
    for j in range(3):
        if j==i:continue
        v=[Q(0)]*3;v[i]=-p[j]/p[i];v[j]=Q(1)
        U.append(tuple(sum(x*y for x,y in zip(v,s)) for s in P0))
    M,N=U
    A=det2(N);C=det2(M);B=det2(plus(M,N))-A-C
    if not (A or B or C):return (M,N)
    if A:
        z=square(B*B-4*A*C)
        if z:return tuple(plus(M,N,Q(1),(-B+q*z)/(2*A)) for q in (-1,1))
    elif B:return (N,plus(M,N,Q(1),-C/B))
def candidates(S,J,z,A,B,C,h,idx,L,P0):
    r,s=(z+1)%3,(z+2)%3
    grid=[(Q(0),Q(1)),(Q(1),Q(0)),(Q(1),Q(1)),(Q(1),Q(-1)),(Q(1),Q(2)),(Q(1),Q(1,2))]
    B0=set(grid);C0=set(grid);a0=[]
    for i,T in enumerate(S):
        U=morph(*B,T[0][r]);V=morph(*C,T[0][s])
        if U:B0.add(norm(U)[1])
        if V:C0.add(norm(V)[1])
        if i not in J:
            p=coords3(A,T[0][z])
            if p:a0.append((i,p))
    D=set()
    for m in B0:
        q=(m[0]*h[0]+m[1]*h[2],m[0]*h[1]+m[1]*h[3])
        if any(q):D.add((m,norm((q[1],-q[0]))[1]))
        else:
            for n in C0:D.add((m,n))
    for n in C0:
        q=(h[0]*n[0]+h[1]*n[1],h[2]*n[0]+h[3]*n[1])
        if any(q):D.add((norm((q[1],-q[0]))[1],n))
        else:
            for m in B0:D.add((m,n))
    D=sorted(D);Nx=list(itertools.combinations(D,3));rng.shuffle(Nx)
    for cand in Nx[:a.max_per_triad]:
        yield cand,'grid'
    for i,p in a0:
        U=hyperker(p,P0)
        if U:
            pairs=[bfac_check(F) for F in U]
            for v in D:
                yield [v,*pairs],f'target-{i}'
def moves(S):
    for J,z in choices(S):
        A,B,C,P0,h,idx,L=setup(S,J,z)
        for triples,why in candidates(S,J,z,A,B,C,h,idx,L,P0):
            W=replace(S,J,z,A,B,C,idx,L,triples)
            if W is not None:
                yield W,dict(three_terms=J,mode=z,smooth=(h[0]*h[3]-h[1]*h[2]!=0),replacement_pair_basis=[[[str(x) for x in q] for q in c] for c in triples],why=why)
seen=set();beam=[];F=Path(a.out);logs=[]
for i,x in enumerate(json.loads(Path('C-FMM-270-Ballard-mixed-noncyclic-maximal-seeds.json').read_text())):
    S=tuple(sorted(term(f) for f in x['terms']))
    if S in seen:continue
    seen.add(S);beam.append((S,i,[]))
for d in range(a.depth):
    bag=[]
    for T,sd,path in beam:
        V=[moves(T)]
        if a.with_flips:
            A,P,Q0=profile(T);V.append(movers(T,A,P))
        for W,op in itertools.chain(*V):
            if W in seen:continue
            seen.add(W)
            AA,PP,DD=profile(W)
            q=next((p for p,v in DD.items() if v>=2),None)
            if q is not None:
                i,j=q;m=next(m for m in range(3) if (i,j,m) not in PP)
                V=merge(W[i],W[j],m)
                S=[z for k,z in enumerate(W) if k not in (i,j)]
                if V:S.append(V)
                assert len(S)<=22 and cert(S)
                z=dict(exact=True,rank=len(S),factors=output(S),seed=sd,sequence=path+[op],merge=[i,j,m])
                F.write_text(json.dumps(z,indent=2));print('EXACT RANK',len(S),sd,path+[op],flush=True);sys.exit()
            score=100*len(PP)-0.07*sum(hsize(t) for t in W)+rng.random()*2+30*(isinstance(op,dict) and op.get('smooth',False))
            bag.append((score,W,sd,path+[op],len(PP)))
    bag.sort(key=lambda z:z[0],reverse=True)
    beam=[q[1:4] for q in bag[:a.width]]
    r=dict(depth=d+1,valid_neighbors=len(bag),seen=len(seen),beam=len(beam),max_contacts=max([x[4] for x in bag],default=0))
    logs.append(r);print(r,flush=True)
    F.write_text(json.dumps(dict(records=logs,exact=False,best_candidates=[dict(seed=s,sequence=p,contacts=h) for W,s,p,h in (w[1:] for w in bag[:12])]),indent=2))
