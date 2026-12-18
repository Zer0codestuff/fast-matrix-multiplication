"""Independent exact composition of E28's 8-direction packet with B's published-local oblique section."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,combinations
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
import sys,json,os
HERE=Path(__file__).resolve().parent;B=HERE.parent/'astra-B';sys.path.append(str(B))
from e12_circuit import circuit,Tape
from specialize_fmm_crop import projection
from complete_fmm_crop import rows
from audit_E20_four_parameter_pair_kernels import audit
from solve_E20_four_parameter_edge_family import linear_solve
from scout_E20_eight_parameter_single_collisions import candidate
from merge_weighted_pairs_exact import norm,normalize
from rankone_slice_locus_packets import exact_rows
from obstruction_collision_packet_ranks import basis, P
from audit_E20_four_parameter_pair_kernels import ev

def apply(Q,w=F(1),U=None):
    V={} if U is None else U
    for k,v in Q.items():
        c=V.get(k,F(0))+w*v
        if c:V[k]=c
        else:V.pop(k,None)
    return V

def section(raw,D):
    shape,T,O,W,sy,fr,tag=raw;a,b,c=shape;ix=D['deleted_coordinate'];shape=(a-1,b,c)
    assert tuple(D['source_shape'])==(a,b,c) and D['cut_axis']==0
    A,U,_=projection(T[0],O[0],[h!=ix for h,k in product(range(a),range(b))]);C=Tape(c*(a-1));x=[C.zero];S=[]
    for r in D['completion_rows']:S.append(sum((F(q)*C.atom(k) for k,q in r),C.zero))
    for h,k in product(range(c),range(a)):
        x.append(S[h] if k==ix else C.atom(h*(a-1)+k-int(k>ix)))
    def val(i):return x[i] if i>=0 else -x[-i]
    for op,i,j in T[2].code[T[2].n+1:]:x.append(val(i)+val(j) if op=='A' else val(i)*j)
    return shape,(A,T[1],C),(U,O[1],[val(i).x for i in O[2]]),W,tag,{abs(x[i].x) for i in fr if x[i].x}

def tname(T,d,u,v):
    kind,V,s=T
    return kind,tuple(u if i==6 else v if i==7 else d if i==-1 else d-1 if i==5 else i for i in V),s[0] if isinstance(s,list) else s

def packet(d,u,v,Q):
    shape,T,O,W,tags,_=Q;C={t:i for i,t in enumerate(tags)};rs=[rows(t) for t in T]
    R=json.load(open(HERE/'mixed-edge-swap-closed-symbolic-certification.json'))['recipes']
    ids=[k for k,(ty,U,s) in enumerate(tags) if {x for x in U if 5<=x<d-1}=={u,v} and (ty=='edge' or ty in ('triangle','triangle_cube') and any(x in (2,3) for x in U))]
    assert len(ids)==56;idx=set(ids)
    def I(T):
        t=C[tname(T,d,u,v)];assert t in idx
        return t
    def f(j,i):return apply(rs[j](O[j][i]),W[i] if not j else 1)
    A={i:[(f(j,i),{}) for j in range(3)] for i in ids};n=[];count=0
    for p,X in enumerate(R):
        D=[]
        for r in X['terms']:
            j=r['mode'];i=I(r['term']);P={}
            for T,w in r['form']:apply(f(j,I(T)),F(w),P)
            if P:A[i][j][1][p]=P
            D.append((i,j,P))
        basis=[]
        for j in range(3):
            forms=[P if h==j else A[i][j][0] for i,h,P in D];K=set().union(*(U.keys() for U in forms));N=[[o.get(k,F(0)) for o in forms] for k in K]
            B0,_=exact_rows(N);basis.append(B0)
        for x,y,z in product(*basis):
            assert not sum(a*b*c for a,b,c in zip(x,y,z)),(p,x,y,z)
            count+=1
        n.append(D)
    return A,n,count

def norm0(V):return norm(tuple(normalize(V)[1]))[0] if V else None

def reduce(H):
    while True:
        n0=len(H)
        for p in range(3):
            q,r=(p+1)%3,(p+2)%3;D=defaultdict(dict)
            for i,(w,F0) in H.items():
                k=(F0[q],F0[r]);apply(dict(F0[p]),w,D[k])
            Z={}
            for i,((Q,R),P) in enumerate(D.items()):
                if not P:continue
                w,U=normalize(P);V,g=norm(tuple(U));L=[(),(),()];L[p],L[q],L[r]=V,Q,R;Z[i]=(w*g,tuple(L))
            H=Z
        if len(H)==n0:return H

def physical(A,i,x):
    E=[];w=F(1)
    for U,P in A[i]:
        H=dict(U)
        for j,Q in P.items():
            if x[j]:apply(Q,x[j],H)
        if not H:return
        c,V=normalize(H);N,g=norm(tuple(V));w*=c*g;E.append(N)
    return w,tuple(E)

def compare(C,n):
    L=[];P=[]
    for (X,V),(Y,W) in C:
        if not (X or V) or not (Y or W):return []
        if not (V or W):
            if norm0(X)!=norm0(Y):return []
        elif V and W:L.append((X,V,Y,W))
        else:P.append((X,V,Y,W))
    if L:
        assert len(L)==1 and not P,(C,L,P)
        X,V,Y,W=L[0]
        if V.keys().isdisjoint(W):
            I,J=list(V),list(W);D=set(X)|set(Y)|set().union(*(q.keys() for q in (*V.values(),*W.values())));k=len(I)+len(J)
            S=[[*(V[i].get(x,0) for i in I),*(-W[j].get(x,0) for j in J),-Y.get(x,0),-X.get(x,0)] for x in D];out=[]
            for r in linear_solve(S,k+1,[k]):
                U=[F(0)]*n
                for i,u in zip(I,r):U[i]=u
                for i,u in zip(J,r[len(I):]):U[i]=u/r[k]
                out.append(U)
            return out
        return candidate(X,V,Y,W,n)
    if not P:return []
    Q=[]
    for r,(X,V,Y,W) in enumerate(P):
        if not V:X,Y=Y,X;V,W=W,V
        E=set(X)|set(Y)|set().union(*(v.keys() for v in V.values()))
        for k in E:Q.append([*(V[i].get(k,0) if i in V else 0 for i in range(n)),*(-Y.get(k,0) if r==z else 0 for z in range(len(P))),-X.get(k,0)])
    return [x[:n] for x in linear_solve(Q,n+len(P),list(range(n,n+len(P))))]

def run(d):
    t0=perf_counter();D=json.load(open(B/f'CROP-COMPLETION-E20-d{d}-COORDINATES.json'));cwd=Path.cwd();os.chdir(B)
    try:raw=circuit(d,variant='e20',meta=True)
    finally:os.chdir(cwd)
    Q=section(raw,D);print('projected',Q[0],'seconds',round(perf_counter()-t0,1),flush=True)
    u,v=5,6;A,Delta,nv=packet(d,u,v,Q);ids=list(A);inv={i:k for k,i in enumerate(ids)}
    zero=(F(0),)*8;n=8;opt={zero};causes=defaultdict(list)
    def allow(x,k):
        x=tuple(x);opt.add(x);causes[x].append(k)
    for i,E in A.items():
        for j,(U,P) in enumerate(E):
            if not P:continue
            V=set(U)|set().union(*(R.keys() for R in P.values()));h=sorted(P)
            for x in linear_solve([[*(P[p].get(k,0) for p in h),-U.get(k,0)] for k in V],len(h),[]):
                z=[F(0)]*n
                for p0,q in zip(h,x):z[p0]=q
                allow(z,('zero',i,j))
    for i,h in combinations(A,2):
        for j,k in combinations(range(3),2):
            if not any(A[q][p][1] for q in (i,h) for p in (j,k)):continue
            for x in compare([(A[i][q],A[h][q]) for q in (j,k)],n):allow(x,('merge',i,h,j,k))
    def state(x):return {i:S for i in A if (S:=physical(A,i,x)) is not None}
    base=len(reduce(state(zero)));res=[]
    for x in sorted(opt):
        r=len(reduce(state(x)))
        if r<base:res.append(dict(parameters=list(map(str,x)),rank=r,causes=causes[x]))
    print('local pair coincidences',len(opt),'baseline',base,'gains',res,'identity checks',nv,'seconds',round(perf_counter()-t0,1),flush=True)
    reduced=[];derivatives=[]
    for j in range(3):
        M=defaultdict(dict)
        for i,E in A.items():
            for k,v0 in E[j][0].items():M[k][('C',i)]=v0
            for p,P in E[j][1].items():
                for k,v0 in P.items():M[k][(p,i)]=v0
        I=sorted(set().union(*(x.keys() for x in M.values())),key=str)
        rows0=[[x.get(i,F(0)) for i in I] for x in M.values()];II=basis([[ev(v) for v in x] for x in rows0]);assert len(exact_rows(rows0)[0])==len(II);keys=list(M);pos=[keys[i] for i in II]
        reduced.append([{i:{r:A[i][j][0][r] for r in pos if r in A[i][j][0]} for i in ids},pos]);print('leg',j,'dimension',len(pos),flush=True)
    H=[[reduced[j][0][i] for j in range(3)] for i in ids]
    E=[[(inv[i],j,{r:P[r] for r in reduced[j][1] if r in P}) for i,j,P in G if P] for G in Delta]
    out=[]
    for j in range(3):
        O=audit(H,E,j,Q[0]);out.append(O);print({k:v for k,v in O.items() if not isinstance(v,list)},'seconds',round(perf_counter()-t0,1),flush=True)
    p=HERE/f'E28-with-B-oblique-crop-d{d}.json';p.write_text(json.dumps(dict(d=d,shape=Q[0],local_pair_baseline=base,candidates=len(opt),local_gains=res,identity_checks=nv,pencils=out),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
