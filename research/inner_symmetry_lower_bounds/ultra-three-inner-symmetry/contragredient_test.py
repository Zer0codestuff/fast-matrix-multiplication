#!/usr/bin/env python3
"""Native nonzero evaluation supports for an inverse-transpose tied frame."""
from itertools import product,combinations
import argparse,json
from transvection_test import F
from full_linear_test import lines,first,norm,ip
def e(n,i):return tuple(int(i==j) for j in range(n))
def vec(F,u,v,a=1):return tuple(F.s(x,F.m(a,y)) for x,y in zip(u,v))
def scale(F,u,a):return tuple(F.m(x,a) for x in u)
def filler(F,x,excluded=None):
    n=len(x);q=F.q
    if excluded is None:ell=e(n,0)
    else:
        i=first(excluded);j=(i+1)%n;ell=[0]*n
        ell[i]=excluded[j];ell[j]=F.N[excluded[i]]
        ell=tuple(ell);assert ip(F,ell,excluded)==0
    p=first(ell)
    def lift(t):
        v=list(t);v.insert(p,0)
        v[p]=F.m(F.s(1,F.N[ip(F,ell,v)]),F.inv(ell[p]))
        return tuple(v)
    outside={u:1 for u in lines(F,n) if u!=excluded and ip(F,ell,u)==0}
    want=list(x)
    for u in outside:want=list(vec(F,want,u,F.N[1]))
    free=tuple(want[j] for j in range(n) if j!=p)
    coeff={e(n-1,j):a for j,a in enumerate(free)}
    coeff[(0,)*(n-1)]=F.s(ip(F,ell,want),F.N[F.s(*free)])
    # lift(0) and lift(e_j) provide these coordinates exactly.
    v0=(0,)*n
    for t,a in coeff.items():v0=vec(F,v0,lift(t),a)
    assert v0==tuple(want)
    configs={}
    for t,u in coeff.items():configs.setdefault(t[1:],[]).append(u)
    baselines={s:next(a for a in range(1,q) if all(F.s(a,b) for b in z)) for s,z in configs.items()}
    for t in product(range(q),repeat=n-1):
        a=F.s(baselines.get(t[1:],1),coeff.get(t,0));assert a
        u=lift(t);b=u[first(u)]
        outside[norm(F,u)]=F.m(a,b)
    assert all(outside.values()) and len(outside)==len(lines(F,n))-int(excluded is not None)
    assert tuple(F.s(*(F.m(v[i],a) for v,a in outside.items())) for i in range(n))==x
    return outside
def formula(F,n):
    L=lines(F,n);q=F.q
    A={x:[[0]*n for _ in range(n)] for x in L}
    B={x:[[0]*n for _ in range(n)] for x in L}
    for i in range(n):B[e(n,i)][i][i]=1
    for i,j in combinations(range(n),2):
        a,b=e(n,i),e(n,j);c=vec(F,a,b)
        for v in (a,b,c):
            A[v][i][j]=F.s(A[v][i][j],1)
            B[v][j][i]=F.s(B[v][j][i],1)
    terms=[]
    for a,T in A.items():
        D={e(n,i):tuple(T[i]) for i in range(n)}
        for u in L:
            W=filler(F,D.get(u,(0,)*n),u)
            terms.extend((a,a,u,v,w) for v,w in W.items())
    for u,T in B.items():
        D={e(n,i):tuple(T[i]) for i in range(n)}
        for a in L:
            W=filler(F,D.get(a,(0,)*n))
            terms.extend((a,b,u,u,w) for b,w in W.items())
    assert len(terms)==2*len(L)**3-len(L)**2
    return terms
def check_eval(F,n,T):
    q=F.q;H=[0]*(n**4)
    for a,b,u,v,w in T:
        assert w
        for i,j,k,l in product(range(n),repeat=4):
            t=n*n*(n*i+j)+n*k+l
            H[t]=F.s(H[t],F.m(a[i],b[j],u[k],v[l],w))
    assert H==[int(i==k and j==l) for i,j,k,l in product(range(n),repeat=4)]
    S={(a,b,u,v) for a,b,u,v,w in T};assert len(S)==len(T)
    gens=0
    for i,j in product(range(n),repeat=2):
        for t in range(1,q):
            if i==j and t==1:continue
            R=set()
            for a,b,u,v in S:
                a=list(a);b=list(b);u=list(u);v=list(v)
                if i==j:
                    u[i]=F.m(t,u[i]);v[i]=F.m(t,v[i])
                    a[i]=F.m(F.inv(t),a[i]);b[i]=F.m(F.inv(t),b[i])
                else:
                    u[i]=F.s(u[i],F.m(t,u[j]));v[i]=F.s(v[i],F.m(t,v[j]))
                    a[j]=F.s(a[j],F.N[F.m(t,a[i])]);b[j]=F.s(b[j],F.N[F.m(t,b[i])])
                R.add(tuple(norm(F,s) for s in (a,b,u,v)))
            assert R==S;gens+=1
    return dict(q=q,n=n,products=len(T),equations=n**4,generator_checks=gens)
def wedges(F,n):
    pairs=list(combinations(range(n),2));P={z:i for i,z in enumerate(pairs)}
    both={};one={}
    for i,j in product(range(n),repeat=2):
        if i==j:continue
        eps=1 if i<j else F.N[1]
        a=P[tuple(sorted((i,j)))]
        both[a,a]=F.s(both.get((a,a),0),F.m(eps,eps))
        one[a,i,j]=eps
    assert all(a==2%F.p for a in both.values())
    assert sum(bool(a) for a in both.values())==(len(pairs) if F.p!=2 else 0)
    assert len(one)==n*(n-1)
    return dict(q=F.q,n=n,double_wedge_nonzeros=sum(bool(a) for a in both.values()),single_wedge_nonzeros=len(one))
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--factors',action='store_true');o=P.parse_args()
    F4=F(2,(1,1,1));F8=F(2,(1,1,0,1))
    T=formula(F4,2);m=check_eval(F4,2,T)
    if o.factors:print(json.dumps(dict(metadata=m,factors=T),indent=2))
    else:
        fillers=[]
        for F0 in (F4,F8):
            c=0
            for u in lines(F0,2):
                for x in product(range(F0.q),repeat=2):filler(F0,x,u);c+=1
            fillers.append(dict(q=F0.q,excluded_line_full_support_targets=c))
        print(json.dumps(dict(native=m,fillers=fillers,wedges=[wedges(f,4) for f in (F(3),F4,F(5),F8)]),indent=2))
