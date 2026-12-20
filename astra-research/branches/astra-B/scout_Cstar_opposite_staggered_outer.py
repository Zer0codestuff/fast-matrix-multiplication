"""Globally fixed non-prefix block embeddings for opposite half zero-core leaves."""
from itertools import permutations,product
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
import json,time,sys
from regroup_E35_band_matched import leaves,HERE,E
from scout_E35_three_band_outer_patterns import r1,support,read,check,ROOT,RULES,winograd_certificate

def rot(Q,T,o):
    q=tuple(Q[i]for i in o);Z=[]
    for W in T:
        X=[]
        for i in range(3):
            a,b=o[i],o[(i+1)%3]
            X.append(W[a]if (a+1)%3==b else tuple((j,k)for k,j in W[b]))
        Z.append(tuple(X))
    return q,tuple(Z)

def compatible(G,ih,x,y,H,K):
    A,B,C=G
    return (any(i==ih for i,j in A)
            and any(i==ih for k,i in C)
            and any(j in H for i,j in A)
            and all(i==x for i,j in A if j in H)
            and any(k in K for k,i in C)
            and all(i==y for k,i in C if k in K)
            and any(j in H for j,k in B)
            and any(k in K for j,k in B))

def run(cap=96,nsrc=24):
    L=leaves();base=dict(L);sec=time.monotonic();cases=local=0;R={}
    for f in ('B-E35-ODD-C-ONLY-TRIANGLE-OUTER-ONE-DEFECT-cap96-sources7-wide-v2.json','B-EVEN-LITA-SHARED-STAR-MASK-FAST-cap96-outer5-sourcesALL.json','B-E35-C-REFINED-V3-PALETTE-cap96-budget4-fullmatched.json'):
        J=json.loads((HERE/f).read_bytes())
        for X in J.get('results',J.get('wins',[])):
            K=tuple(sorted(X.get('shape',X.get('sorted_shape'))));base[K]=min(base[K],X.get('rank',X.get('new')))
    source=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_bytes())
    db={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_bytes())['schemes']if r.get('file')}
    categories=(3,2,2);V=tuple(product(*map(range,categories)));I={v:i for i,v in enumerate(V)}
    def rectangles(active,sizes):
        A=[]
        for H in product(*(range(1,1<<n)for n in categories)):
            J0=tuple(tuple(i for i in range(n)if h>>i&1)for n,h in zip(categories,H));W=tuple(product(*J0));u=sum(1<<I[t]for t in W)
            if u&~active:continue
            K=tuple(sorted(sum(sz[i]for i in j)for sz,j in zip(sizes,J0)))
            if min(K)>0:A.append((u,L[K]))
        return A
    @lru_cache(None)
    def score(F,sizes):
        E0=[set(T[0]for T in U)for U in F];E1=[set(T[1]for T in F[i-1])for i in range(3)]
        dims=tuple(sum(sizes[i][k]for k in E0[i]&E1[i])for i in range(3))
        if not min(dims):return 0,dims
        old=L[tuple(sorted(dims))];X={t for t in V if all((t[i],t[(i+1)%3])in F[i]for i in range(3))}
        if not X:return 0,dims
        active=sum(1<<I[t]for t in X);A=rectangles(active,sizes);N=[[(u,c)for u,c in A if u>>i&1]for i in range(len(V))]
        @lru_cache(None)
        def dp(u):
            if not u:return 0
            k=(u&-u).bit_length()-1
            return min(c+dp(u^v)for v,c in N[k]if not v&~u)
        return min(old,dp(active)),dims
    F0=[]
    for W in source:
        f=W['file'];Q=tuple(W['shape'])
        if max(Q)>5 or 3 not in Q or min(Q)<2:continue
        X=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(Q,db[f]))
        try:check(X,Q)
        except AssertionError:continue
        T=support(X,Q);record=set();cnt=hit=0
        for perm in permutations(range(3)):
            q,t=rot(Q,T,perm)
            if q[0]!=3:continue
            for ih,x,y in permutations(range(3)):
              for j,k in product(range(1,2**q[1]-1),range(1,2**q[2]-1)):
                H={a for a in range(q[1])if j>>a&1};K={a for a in range(q[2])if k>>a&1}
                fix=[i for i,G in enumerate(t)if compatible(G,ih,x,y,H,K)]
                if not fix:continue
                P=(tuple((0,1,2)if a==ih else ((0,2)if a==x else (0,1)) for a in range(3)),tuple((0,1)if a in H else (0,)for a in range(q[1])),tuple((0,1)if a in K else (0,)for a in range(q[2])))
                z=tuple(tuple(tuple(sorted({(x,y)for a,b in G[i]for x in P[i][a]for y in P[(i+1)%3][b]}))for i in range(3))for G in t)
                key=q,z,tuple(sorted(fix))
                if key in record:continue
                record.add(key)
                for d in range(6,24):
                    a=2*d
                    for even in (False,True):
                        b=a+int(not even)
                        for m in range(3,d-1):
                            v=((a-2*m,m,m),(b-2*m,2*m),(b-2*m,2*m))
                            X1=tuple(sum(sum(v[i][j]for j in S)for S in P[i])for i in range(3))
                            if max(X1)>cap:continue
                            shape=tuple(sorted(X1))
                            p0=(a**3+9*a*a+17*a+12)//3 if even else r1(d)
                            z0=p0-16*m*(m-1)*(m-2)//6+2*m*(m-1)-(6*m*(m-1)if even else 8*m*m-5*m-6)
                            if z0>=L[a,b,b]:continue
                            U=[score(F,v)for F in z]
                            if any(S!=(a,b,b) for i,(r,S)in enumerate(U)if i in fix):continue
                            old=sum(r for r,S in U);new=sum(min(r,z0)if i in fix else r for i,(r,S)in enumerate(U));cnt+=1;hit+=int(new<old)
                            A=R.setdefault(shape,[base[shape],base[shape],None]);A[0]=min(A[0],old)
                            if new<A[1]:A[1]=new;A[2]=dict(shape=X1,source=f,outer_axes=perm,outer_shape=q,embedding=P,macro_sizes=v,old_stencil=old,leaf_prices=U,changed_leaf_ids=[i for i in fix if z0<U[i][0]],leaf_rank=z0,d=d,m=m,even=even)
        if record:
            F0.append((f,len(record),cnt,hit));cases+=cnt;local+=hit;print(F0[-1],time.monotonic()-sec,flush=True)
            if len(F0)>=nsrc:break
    Y=sorted((dict(sorted_shape=S,old=o,rank=n,gain=o-n,**W)for S,(o,n,W)in R.items()if W and n<o),key=lambda j:-j['gain'])
    J=dict(cap=cap,tested=cases,same_stencil_gains=local,strict=len(Y),results=Y,sources=F0,scope='same staggered block embeddings and same exact macro-box split controls on all leaves; fixed injection per outer axis label, no flat outer construction until separately replayed',seconds=time.monotonic()-sec)
    Path(f'B-E35-CSTAR-OPPOSITE-STAGGERED-OUTER-cap{cap}-sources{nsrc}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('results','sources')else v[:6]for k,v in J.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 96,int(sys.argv[2])if len(sys.argv)>2 else 24)
