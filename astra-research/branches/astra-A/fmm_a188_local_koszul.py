"""General one-/two-mode exterior-product flattenings of the native 13-product packet over F2."""
from fmm_a182_dominant_fiber_search import *
from math import comb
from functools import lru_cache

@lru_cache(maxsize=128)
def wedge(n,p):
    if p<0 or p>n:return []
    L=[sum(1<<j for j in c) for c in combinations(range(n),p)];W=[sum(1<<j for j in c) for c in combinations(range(n),p+1)];Y={c:i for i,c in enumerate(W)}
    return [[(i,Y[c|(1<<j)]) for i,c in enumerate(L) if not(c>>j&1)] for j in range(n)]

def one(T,D,axis,p):
    X=(axis+1)%3;Y=(axis+2)%3;n=D[axis];m=D[X];k=D[Y];h=comb(n,p);l=comb(n,p+1);E=[0]*(h*m)
    W=wedge(n,p)
    for t in T:
        a,b,c=t[axis],t[X],t[Y]
        for i,j in W[a]:E[i*m+b]^=1<<(j*k+c)
    return E,l*k,comb(n-1,p)

def both(T,D,axis,p,q):
    X=(axis+1)%3;Y=(axis+2)%3;n=D[axis];m=D[X];k=D[Y];h=comb(n,p);l=comb(n,p+1);g=comb(m,q);v=comb(m,q+1);E=[0]*(h*g*k)
    A=wedge(n,p);B=wedge(m,q)
    for t in T:
        x,y,z=t[axis],t[X],t[Y]
        for i,j in A[x]:
            for k0,l0 in B[y]:E[(i*g+k0)*k+z]^=1<<(j*v+l0)
    return E,l*v,comb(n-1,p)*comb(m-1,q)

def rowcolumn(E,n):
    Z=[0]*n
    for i,w in enumerate(E):
        for k in indices(w):Z[k]|=1<<i
    return Z

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('fiber',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    sh,T0=data(a.native);J=json.loads(a.fiber.read_bytes())['native_anchors'];N=len(J);V=[tuple(bits0(v) for v in T0[i]) for i in J];D=tuple(rowrank(u[k] for u in V) for k in range(3));Q=[Coord(w[k] for w in V) for k in range(3)];T=set()
    for w in V:T.symmetric_difference_update(product(*(list(indices(q.to(v))) for q,v in zip(Q,w))))
    H=[]
    for k in range(3):
        n,m,r=D[k],D[(k+1)%3],D[(k+2)%3]
        for p in range(n):
            d=comb(n-1,p)
            if min(comb(n,p)*m,comb(n,p+1)*r)<=d*(N-3):continue
            E,M,d=one(T,D,k,p);rr=rowrank(E);c=(rr+d-1)//d
            assert rr<=N*d
            if c>=N:assert rowrank(rowcolumn(E,M))==rr
            H.append(dict(kind='Koszul',axis=k,degree=p,rows=M,columns=len(E),rank=rr,divisor=d,rank_lower=c));print(H[-1],flush=True)
        for p in range(n):
            for q in range(m):
                d=comb(n-1,p)*comb(m-1,q)
                if min(comb(n,p)*comb(m,q)*r,comb(n,p+1)*comb(m,q+1))<=d*(N-3):continue
                if p*q==0:continue
                E,M,d=both(T,D,k,p,q);rr=rowrank(E);c=(rr+d-1)//d
                assert rr<=N*d
                if c>=N:assert rowrank(rowcolumn(E,M))==rr
                H.append(dict(kind='two-mode Koszul',axis=k,degree=[p,q],rows=M,columns=len(E),rank=rr,divisor=d,rank_lower=c));print(H[-1],flush=True)
    with a.out.open('x') as q:json.dump(dict(native=a.native.name,anchors=J,compact_factor_dims=D,cells=len(T),best_lower=max(q['rank_lower'] for q in H),results=H,
        scope='Unrestricted rank lower bounds over F2 for the local finite packet; hence lower bounds for an integral replacement keeping all other native products fixed. Failure to close does not constrain rational rank.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
