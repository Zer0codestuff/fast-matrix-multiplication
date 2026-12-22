"""Independent compact tensor shape checks, slice commutators and Koszul lower bounds."""
from pathlib import Path
import math,collections as co,itertools as it,json
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
P=m.P
Z=Path('FMM-A1239-portal-axis-boundary-pole-packets.json')
def marginal_pivots(X):
    bs=[]
    for h in range(3):
        # columns indexed by pair, rows by axis; projection onto pivot coordinate rows injective.
        V=co.defaultdict(dict)
        for t,c in X.items():V[t[(h+1)%3],t[(h+2)%3]][t[h]]=c
        pp,ker=dependencies(V.values())
        bs.append(pp)
    return bs
def compact(W):
    L=marginal_pivots(W)
    idx=[dict(zip(q,range(len(q))))for q in L]
    X={tuple(I[a]for I,a in zip(idx,t)):c for t,c in W.items()if all(a in I for a,I in zip(t,idx))}
    return X,tuple(map(len,L))
def mat_inv(A):
    n=len(A); S=[r.copy()+[int(i==j)for j in range(n)]for i,r in enumerate(A)]
    for i in range(n):
        k=next((k for k in range(i,n)if S[k][i]),None)
        if k is None:return
        S[i],S[k]=S[k],S[i]
        iv=pow(S[i][i],-1,P);S[i]=[(x*iv)%P for x in S[i]]
        for k,r in enumerate(S):
            if k!=i and (v:=r[i]):S[k]=[(x-v*y)%P for x,y in zip(r,S[i])]
    return [r[n:]for r in S]
def mm(A,B):
    return [[sum(a*b for a,b in zip(u,col))%P for col in zip(*B)]for u in A]
def rank_dense(A):
    a=co.defaultdict(dict)
    for i,U in enumerate(A):
        for j,c in enumerate(U):
            if c:a[j][i]=Q(c)
    return len(dependencies(a.values(),P)[0])
def slices(X,d,h,ordinal=0):
    a,b=(h+1)%3,(h+2)%3
    r=min(d[a],d[b]); R=[[[0]*r for _ in range(r)]for l in range(d[h])]
    try:
        # Either identity on the smaller side; take a cyclic r-coordinate restriction on larger.
        xa={j%d[a]:v for v,j in enumerate(range(ordinal,ordinal+r))}
        xb={j%d[b]:v for v,j in enumerate(range(ordinal,ordinal+r))}
        for t,c in X.items():
            if t[a] in xa and t[b] in xb:
                R[t[h]][xa[t[a]]][xb[t[b]]]=m.pm(c)
    except ValueError:return []
    return R
def ratpol_comb(L,seed):
    n=len(L[0])
    c=[pow(seed,j,P)for j in range(len(L))]
    return [[sum(w*T[i][j]for w,T in zip(c,L))%P for j in range(n)]for i in range(n)]
def commutator(X,d,need):
    best=max(d); detail=None
    for h in range(3):
        for ordinal in range(min(9,d[(h+1)%3],d[(h+2)%3])):
            L=slices(X,d,h,ordinal);r=len(L[0]);Qmax=0
            if r+(r+1)//2 <=best:continue
            for seed in range(1,11):
                U=mat_inv(ratpol_comb(L,seed))
                if not U:continue
                N=[mm(V,U)for V in L]
                test=[*N,*(ratpol_comb(N,seed+8+j)for j in range(3))]
                for i,j in it.combinations(range(len(test)),2):
                    A,B=mm(test[i],test[j]),mm(test[j],test[i])
                    t=rank_dense([[(x-y)%P for x,y in zip(u,v)]for u,v in zip(A,B)])
                    r0=r+(t+1)//2
                    if r0>best:best=r0;detail=dict(mode=h,ordinal=ordinal,seed=seed,C=(i,j),invertible_slice_order=r,commutator_rank=t)
                    if best>=need:return best,detail
                break
    return best,detail
def koszul(X,d,h,degree):
    a,b=(h+1)%3,(h+2)%3; dp=d[h]
    ws=list(it.combinations(range(dp),degree)); ws1=list(it.combinations(range(dp),degree+1))
    out=[{}for z in it.product(ws,range(d[a]))]
    wi={x:i for i,x in enumerate(ws1)}
    D=co.defaultdict(list)
    for q,c in X.items():D[q[a]].append((q[h],q[b],c))
    for j,w in enumerate(ws):
        for x,P0 in D.items():
            V=out[j*d[a]+x]
            for i,z,c in P0:
                if i not in w:
                    r=wi[tuple(sorted((*w,i)))]*d[b]+z
                    v=V.get(r,0)+(-1)**sum(a<i for a in w)*c
                    if v:V[r]=v
                    else:V.pop(r,None)
    R=len(dependencies(out,P)[0])
    return (R+math.comb(dp-1,degree)-1)//math.comb(dp-1,degree),R
def main():
    H=[]
    for label,groups in json.loads(Z.read_text())['axes']:
        for g in groups:
            n=len(g['indices'])
            if max(g['shape_bound'])>=n or n>20:continue
            W={tuple(A[:3]):Q(A[-1])for A in g['exact_t']}
            X,d=compact(W);assert list(d)==g['shape_bound']
            b,proof=commutator(X,d,n);K=[]
            if b<n:
                for h in sorted(range(3),key=lambda j:d[j]):
                    for p in (1,2,3,4):
                        if math.comb(d[h],p)*d[(h+1)%3]>2400 or p>=d[h]:continue
                        a,e=koszul(X,d,h,p);K.append([h,p,a,e]);b=max(b,a)
                        if b>=n:break
                    if b>=n:break
            row=dict(label=label,indices=g['indices'],shape=d,rational_rank_lower=b,commutator=proof,Koszul=K)
            print(row,flush=True);H.append(row)
    with Path('FMM-A1240-pole-packet-rank-obstructions.json').open('x')as file:json.dump(H,file,indent=2);file.write('\n')
if __name__=='__main__':main()
