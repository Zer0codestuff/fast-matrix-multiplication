"""Optimize the free odd-LITA column source via exact invariant pair collisions."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,combinations
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
from math import gcd,lcm
import json,sys
from verify_odd_LITA_uniform_orbit_samples import HERE,ROOT,construct,allow_gamma,trace,label
from scout_E28_with_B_oblique_crop import apply,reduce
from merge_weighted_pairs_exact import norm,normalize


def data(d,mask):
    n=2*d+1;U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True)
    U._check_dimension=lambda N:None;allow_gamma(U);c=U._Coordinates(n);views=(U._View(c),)*3;A=[];T=[]
    if mask:
        P,Q=construct.odd_basis(n);L=[[(j,int(v)) for j,v in enumerate(r) if v] for r in P];K=[[(j,int(v)) for j,v in enumerate(r) if v] for r in Q]
    for f,X in trace(U,d):
        for t,E in zip(X,f(c,views),strict=True):
            v=[]
            for j,W in enumerate(E):
                R=dict(W);z=R.pop(-1,0)
                if mask:
                    T0=defaultdict(int)
                    for i,x in R.items():
                        a,b=divmod(i,n)
                        for (u,p0),(v0,q0) in product(L[a],K[b]):
                            if j in mask and u==n-1 or (j+1)%3 in mask and v0==n-1:continue
                            T0[u*n+v0]+=x*p0*q0
                    R={i:x for i,x in T0.items() if x}
                v.append((R,z))
            A.append(v);T.append(t)
    assert len(A)==U.lita_odd_rank(n)+6
    return A,T,c.grid


def coords(d,mark,mask,phase):
    n=2*d+1;K=d+1;H=defaultdict(list)
    def coef(z):
        if mask:
            if z==2*d:return 0,3
            a,i=divmod(z,d)
            return a,i if i<2 else 2 if i==d-1 else i+2
        a,i=divmod(z,K);return a,label(i,d)
    for i,j in product(range(n),repeat=2):
        if phase in mask and i==n-1 or (phase+1)%3 in mask and j==n-1:continue
        a,u=coef(i);b,v=coef(j);W={};fixed=4 if mask else 3
        T=tuple(x if x<fixed+mark else W.setdefault(x,fixed+mark+len(W)) for x in (u,v));H[a,b,*T].append(i*n+j)
    G=list(H.values());rep=[g[0] for g in G];I={x:i for i,g in enumerate(G) for x in g};return G,rep,I


def proj(U,G,I):
    V=defaultdict(dict)
    for i,x in U.items():V[I[i]][i]=x
    W={};K={}
    for s,D in V.items():
        C=Counter(D.values());C[0]+=len(G[s])-len(D);h=max(C.values());q=[x for x,c in C.items() if c==h]
        if len(q)==1:a=q[0]
        else:a=next(D.get(i,0) for i in G[s] if D.get(i,0) in q)
        if a:
            for i in G[s]:
                b=D.get(i,0)-a
                if b:W[i]=b
        else:W.update(D)
    if not W:return None,1
    p,c=norm(tuple(sorted(W.items())));return p,c


def spin(E,G,rep,I):
    Q=proj(E[0],G,I);r={s:E[0][i] for s,i in enumerate(rep) if i in E[0]};return (*Q,r,E[1])


def solve(d,mark,mask):
    t0=perf_counter();A,T,gr=data(d,mask);M0=[coords(d,mark,mask,j) for j in range(3)];dead=[False]*len(A);W=[[] for _ in range(3)];ids=[{} for _ in range(3)];C=[Counter() for _ in range(3)];q0=[Counter() for _ in range(3)]
    N=len(A);zero=();Q=[]
    for i,E in enumerate(A):
        U=[]
        for j,(D,l) in enumerate(E):
            G,rep,I=M0[j];key,rhs,r,c=spin((D,l),G,rep,I);mp=ids[j];s=mp.setdefault(key,len(mp));U.append((s,rhs,r,c,key is None));
            if key is None and c:
                p=tuple((i,F(-z,c)) for i,z in sorted(r.items()) if z);C[j][p]+=1;W[j].append(i)
            if not (D or l):dead[i]=True
        Q.append(U)
    print('forms',N,'invariant coordinates',[len(g) for g,q,p in M0],'quotient classes',list(map(len,ids)),'invariant forms',list(map(len,W)),'zero incidence',list(map(len,C)),'sec',round(perf_counter()-t0,1),flush=True)
    pivot_candidates=set();P0=Counter();L=[];base=Counter();stats=Counter()
    def setrow(i,h,j):
        a,ka,U,c,z=Q[i][j];b,kb,V,e,y=Q[h][j];assert a==b
        if z:return False,None # invariant-only pair cases handled by testing zero candidates
        f=F(ka,kb);lam=c-f*e;rhs={k:f*V.get(k,0)-U.get(k,0) for k in set(U)|set(V)};rhs={k:r for k,r in rhs.items() if r}
        if not lam:return not rhs,None
        return True,tuple((k,r/lam) for k,r in sorted(rhs.items()))
    for j,k in combinations(range(3),2):
        J=defaultdict(list)
        for i,E in enumerate(Q):
            if not dead[i]:J[E[j][0],E[k][0]].append(i)
        for G0 in J.values():
            if len(G0)<2:continue
            for i,h in combinations(G0,2):
                stats['small candidate comparisons']+=1
                ok,x=setrow(i,h,j);good,y=setrow(i,h,k)
                if not ok or not good:continue
                if x is None and y is None:base[j,k]+=1;continue
                if x is not None:q0[j][x]+=1
                if y is not None:q0[k][y]+=1
                if x is None or y is None or x==y:P0[y if x is None else x]+=1
                if (x==zero or x is None) and (y==zero or y is None):continue
                L.append((j,k,x,y,i,h))
    print('both-pair affine candidates',len(L),'pair comparisons',dict(stats),'constant pairs',dict(base),'zero candidates top',[C0.most_common(3) for C0 in C],flush=True)
    def lift(j,P):return {k:v for i,v in P for k in M0[j][0][i] if v}
    @memo(256)
    def evaluate(j,P):
        P=lift(j,P);R=[]
        for E in A:
            v,c=E[j];U=dict(v)
            if c:apply(P,c,U)
            if not U:R.append(None);continue
            t,V=normalize(U);b,s=norm(tuple(V));R.append((t*s,b))
        return R
    def rank(P):
        V=[];arrays=[evaluate(j,p) for j,p in enumerate(P)]
        for i,E in enumerate(zip(*arrays)):
            if any(z is None for z in E):continue
            t=F(1);J=[]
            for a,s in E:t*=a;J.append(s)
            V.append((t,tuple(J)))
        return len(V),len(reduce(dict(enumerate(V))))
    orig=(zero,)*3;r0=rank(orig);choices={orig};allzero=Counter()
    for S in C:allzero.update(S)
    for P,s in (P0+allzero).most_common(10):choices.add((P,)*3)
    for j in range(3):
        for P,s in (q0[j]+C[j]).most_common(6):
            T0=[zero]*3;T0[j]=P;choices.add(tuple(T0))
    best2=Counter()
    for j,k,x,y,i,h in L:
        T0=[zero]*3;T0[j]=zero if x is None else x;T0[k]=zero if y is None else y;best2[tuple(T0)]+=1
    for s,r in best2.most_common(15):choices.add(s)
    for S0 in product(*[[(q,sc) for q,sc in (q0[j]+C[j]).most_common(2)] for j in range(3)]):choices.add(tuple(q for q,r in S0))
    def pred(s):
        c=sum(C[j].get(x,0) for j,x in enumerate(s));a=sum((x is None or x==s[j]) and (y is None or y==s[k]) for j,k,x,y,i,h in L)
        return c+a
    print('baseline',r0,'candidates',len(choices),'sec',round(perf_counter()-t0,1),flush=True)
    out=[]
    for x in sorted(choices,key=lambda p:(-pred(p),p))[:24]:
        n,s=rank(x);print('projective restored rank',n,s,'heuristic',pred(x),'params',list(map(len,x)),'sec',round(perf_counter()-t0,1),flush=True)
        out.append(dict(proj=list(map(len,x)),original_terms=n,products=s,predicted=pred(x),parameters=[[(i,str(z)) for i,z in u] for u in x]))
    (HERE/f'E35-odd-gamma-collisions-d{d}-marked{mark}-mask{"".join(map(str,mask)) or "none"}.json').write_text(json.dumps(dict(d=d,mark=mark,baseline=list(r0),exact_candidates=out,coordinate_orbits=[g for g,q,p in M0],num_pair_proposals=len(L)),indent=2)+'\n')
if __name__=='__main__':solve(int(sys.argv[1]),int(sys.argv[2]),tuple(map(int,sys.argv[3])) if len(sys.argv)>3 else ())
