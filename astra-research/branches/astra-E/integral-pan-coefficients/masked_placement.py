#!/usr/bin/env python3
"""Exhaust all coordinate placements of the two tail-tail masks on a known public tape."""
from projected_comparator import *
from itertools import combinations
def oriented(raw,P):
    R=[]
    for a,b in ((0,1),(1,2),(0,2)):
        i,j=P[a],P[b]
        k=((0,1),(1,2),(0,2)).index((min(i,j),max(i,j)))
        R.append(raw[k]if i<j else raw[k].transpose(0,2,1))
    return R
def posmask(X,g):
    r,h,k=X.shape; assert h==k
    M=np.any(X!=0,axis=2).astype(np.int64) @ (2**np.arange(h))
    N=np.any(X!=0,axis=1).astype(np.int64) @ (2**np.arange(h))
    def zeta(V):
        T=[0]*(2**h)
        for t,x in enumerate(V):
            if int(x).bit_count()<=g:T[int(x)]|=1<<t
        for p in range(h):
            b=1<<p
            for i in range(len(T)):
                if i&b:T[i]|=T[i-b]
        return T
    return zeta(M),zeta(N)
def antichain(M):
    Z=[]
    for a,i in sorted(M.items(),key=lambda z:-z[0].bit_count()):
        if not any((a&b)==a for b,k in Z):Z.append((a,i))
    return Z
def candidate(raw,g):
    h=len(raw[0][0]);C=list(map(lambda t:sum(1<<j for j in t),combinations(range(h),g)))
    A,S=posmask(raw[0],g);B,K=posmask(raw[1],g)
    best=(-1,None)
    # First get real upper limits for each J; only enumerate component pairs
    # whose sum of support sizes could beat the incumbent.
    bins=[]
    for j in C:
        lim=max((A[i]&S[j]).bit_count()for i in C)+max((B[j]&K[k]).bit_count()for k in C)
        bins.append((lim,j))
    for lim,j in sorted(bins,key=lambda a:a[0],reverse=True):
        if lim<=best[0]:break
        X=[(a.bit_count(),a,i)for a,i in antichain({A[i]&S[j]:i for i in C})]
        Y=[(b.bit_count(),b,k)for b,k in antichain({B[j]&K[k]:k for k in C})]
        for na,u,i in X:
            if na+Y[0][0]<=best[0]:break
            for nb,v,k in Y:
                if na+nb<=best[0]:break
                val=(u|v).bit_count()
                if val>best[0]:best=val,(i,j,k)
    return best
def main():
    report=[]
    for q,g,r in [(8,2,651),(10,2,1068),(8,4,1068),(10,4,1725),(12,2,1725),(12,4,2401)]:
        h=q+g;n=q+h
        raw,p=author(h,r);best=(3*r,None,None)
        for P in permutations(range(3)):
            Z=oriented(raw,P);m,I=candidate(Z,g);R=2*r-m
            if R<best[0]:best=(R,P,I)
        R,P,I=best;F=oriented(raw,P);D=[]
        for x in I:
            split=[j for j in range(h)if not (x>>j&1)]+[j for j in range(h)if x>>j&1]
            D.append(split)
        T=[a[:,D[i],:][:,:,D[j]]for a,(i,j)in zip(F,[(0,1),(1,2),(0,2)],strict=True)]
        G,H0=ws(n,q,g)
        L0=pure(ordinary(G,T));L1=pure(ordinary(H0,raw))
        assert len(L0)+len(L1)==R
        _,Z,A=reroute(q,g,True)
        M=A['base_parts'];hybrid=sum(M[1:])
        Q=Z[:M[0]]+L0+L1+Z[sum(M):]
        exact=check(n,Q);Q1=merge(Q);r1=len(Q1)
        if r1!=len(Q):check(n,Q1)
        U=dict(n=n,q=q,g=g,known_pin=p,independently_oriented_r=R,native_cuts=D,permutation=P,
            whole_after_merge=r1,hybrid_high=hybrid,hybrid_whole=len(Z),whole_verified=exact)
        if len(Z)<r1:
            for k,terms in [('provenance-control',Q1),('provenance-hybrid',Z)]:
                f=HERE/f'{k}-q{q}g{g}-m{len(terms)}.json.gz'
                V=dict(shape=[n]*3,physical=check(n,terms),factors=[[[[i,c]for i,c in sorted(u.items())]for u in t]for t in terms])
                f.write_bytes(gzip.compress((json.dumps(V,separators=(',',':'))+'\n').encode(),mtime=0));U[k]=dict(file=f.name,sha=sh(f))
        report.append(U);print(U,flush=True)
    (HERE/'masked-placement.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':main()
