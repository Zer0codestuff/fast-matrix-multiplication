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
    categories=(3,3,2);V=tuple(product(*map(range,categories)));I={v:i for i,v in enumerate(V)}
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
    F0=[];close={};arr=[]
    def cover(G,a,b):
        for S in range(1<<a):
            T=sum(1<<j for j in {j for i,j in G if not (S>>i&1)})
            # Remove left vertices all of whose neighbors are already
            # covered. The right side by construction is indispensable.
            if any(not any(a==i and not(T>>j&1)for a,j in G)for i in range(a)if S>>i&1):continue
            yield S,T
    @lru_cache(None)
    def cv(G,a,b):
        return tuple(cover(G,a,b))
    def pool(q,t):
        i0,j0,k0=q
        for A,B,C in t:
            for (A0,A1),(B0,B1),(C0,C1) in product(cv(A,i0,j0),cv(B,j0,k0),cv(C,k0,i0)):
                yield tuple(tuple((0,*(x for x,M in ((1,S),(2,T)) if n>x and not (M>>a&1))) for a in range(k)) for (S,T,k,n) in ((A0,C1,q[0],3),(A1,B0,q[1],3),(B1|C0,0,q[2],2)))
    seeds=[]
    for f in HERE.glob('*_Q_B-E35-OPPOSITE-MULTISTAR-NONLOCAL-*-certificate.json'):
        W=json.loads(f.read_bytes());a,b,c=W['shape'];d=a//2;ms=W['mask_counts'];k=ms[2]//2;m=int(k**0.5);n=2*m-ms[0]//m
        if n>1 and ms==[m*(2*m-n),n*2*m,2*m*m]:seeds.append((d,m,n,W['rank'],f.name))
    print('physical seeds',seeds,flush=True)
    for W in source:
        f=W['file'];Q=tuple(W['shape'])
        if max(Q)>5 or min(Q)<2:continue
        if f in ('Strassen','Winograd'):
            O=RULES if f=='Strassen'else winograd_certificate()['outer_signs']
            X=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in O)
        else:
            X=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(Q,db[f]))
        try:check(X,Q)
        except AssertionError:continue
        T=support(X,Q);record=set();cnt=hit=0
        for perm in permutations(range(3)):
            q,t=rot(Q,T,perm)
            if not 2<=q[0]<=4:continue
            for P in pool(q,t):
                if not all(set.union(*(set(V)for V in S))==set(range(n))for S,n in zip(P,categories)):continue
                z=tuple(tuple(tuple(sorted({(x,y)for a,b in G[i]for x in P[i][a]for y in P[(i+1)%3][b]}))for i in range(3))for G in t)
                key=q,z
                if key in record:continue
                record.add(key)
                fix=[i for i,F in enumerate(z)if
                     (1,1)not in F[0] and (2,1)not in F[1] and (1,2)not in F[2]]
                if not fix:continue
                for d,m,n,z0,leaf_archive in seeds:
                    a=2*d;J=a+1;K=a+1
                    v=((a-2*m,m,m),(J-2*m,2*m-n,n),(K-2*m,2*m))
                    X1=tuple(sum(sum(v[i][j]for j in S)for S in P[i])for i in range(3))
                    if max(X1)>cap:continue
                    shape=tuple(sorted(X1))
                    if z0>=L[a,J,K]:continue
                    U=[score(F,v)for F in z]
                    old=sum(r for r,S in U);new=sum(min(r,z0)if i in fix else r for i,(r,S)in enumerate(U));cnt+=1;hit+=int(new<old)
                    M=[i for i in fix if z0<U[i][0]]
                    A=R.setdefault(shape,[base[shape],base[shape],None]);A[0]=min(A[0],old)
                    if M:
                        W0=dict(shape=X1,source=f,outer_axes=perm,outer_shape=q,embedding=P,macro_sizes=v,old_stencil=old,leaf_prices=U,changed_leaf_ids=M,leaf_rank=z0,d=d,m=m,star_count=n,leaf_archive=leaf_archive)
                        b0=max(base[shape]-new, -10**8)
                        if shape not in close or b0>close[shape][0]:close[shape]=(b0,new,W0)
                        if new<A[1]:A[1]=new;A[2]=W0
        if cnt:
            F0.append((f,len(record),cnt,hit));cases+=cnt;local+=hit;print(F0[-1],time.monotonic()-sec,flush=True)
            Path('B-E35-OPPOSITE-MULTISTAR-COVER-PARTIAL.json').write_text(json.dumps(dict(sources=F0,cases=cases,local=local,close=sorted(close.values(),key=lambda z:-z[0])[:20]),indent=2)+'\n')
            if len(F0)>=nsrc:break
    Y=sorted((dict(sorted_shape=S,old=o,rank=n,gain=o-n,**W)for S,(o,n,W)in R.items()if W and n<o),key=lambda j:-j['gain'])
    J=dict(cap=cap,tested=cases,same_stencil_gains=local,strict=len(Y),results=Y,sources=F0,best_same_stencil=sorted(close.values(),key=lambda z:-z[0])[:50],scope='complete minimal vertex covers for individual target-leaf literal masks, other leaves priced at same staggered embedding; only maximal widths, fixed shared gauge; no full record until physically replayed',seconds=time.monotonic()-sec)
    Path(f'B-E35-CSTAR-OPPOSITE-STAGGERED-OUTER-COVER-cap{cap}-sources{nsrc}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('results','sources','best_same_stencil')else v[:6]for k,v in J.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 96,int(sys.argv[2])if len(sys.argv)>2 else 24)
