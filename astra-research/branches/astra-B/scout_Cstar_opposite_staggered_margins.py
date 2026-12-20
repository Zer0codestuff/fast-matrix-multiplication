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
    F0=[];close={};arr=[]
    def pool(q,t):
        i0=q[0];j0=q[1];k0=q[2]
        for j,k in product(range(1,2**j0-1),range(1,2**k0-1)):
            H={a for a in range(j0)if j>>a&1};K={a for a in range(k0)if k>>a&1};seen=set()
            for A,B,C in t:
                AX=frozenset(i for i,j in A if j in H);CY=frozenset(i for k,i in C if k in K)
                if not AX or not CY or AX&CY or not any(j in H for j,k in B)or not any(k in K for j,k in B):continue
                if (AX,CY) in seen:continue
                seen.add((AX,CY));Z=[i for i in range(i0)if i not in AX|CY]
                # Other labels can be fully high (2 disjoint tails), a
                # second copy of either narrow type, or a base only.
                op=((0,1,2),(0,2),(0,1),(0,))
                for e in product(range(4),repeat=len(Z)):
                    if e.count(0)>1:continue
                    V=[(0,2)if a in AX else (0,1)if a in CY else None for a in range(i0)]
                    for a,b in zip(Z,e,strict=True):V[a]=op[b]
                    yield (tuple(V),tuple((0,1)if a in H else (0,)for a in range(j0)),tuple((0,1)if a in K else (0,)for a in range(k0)))
    for W in source:
        f=W['file'];Q=tuple(W['shape'])
        if f not in ('Strassen','Winograd','known/section3/2x3x3-r16-perminov_ZT-fa9f6d8.json'):continue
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
            if q[0]!=2:continue
            for P in pool(q,t):
                z=tuple(tuple(tuple(sorted({(x,y)for a,b in G[i]for x in P[i][a]for y in P[(i+1)%3][b]}))for i in range(3))for G in t)
                key=q,z
                if key in record:continue
                record.add(key)
                fix=[i for i,F in enumerate(z)if
                     (1,1)not in F[0] and (1,2)not in F[2] and
                     {(a,b)for a,b in F[0] if a==1}=={(1,0)} and
                     {(a,b)for a,b in F[2] if b==2}=={(0,2)} and
                     all({k for _,k in F[i-1]} & {k for k,_ in F[i]}==set(range(categories[i])) for i in range(3))]
                if not fix:continue
                for d in range(6,23):
                    a=2*d
                    for typ in (0,1,2,3):
                        even=typ==0;J=a+int(typ in (1,2));K=a+int(typ!=0)
                        for m in range(3,d-1):
                          for x,y,z1,j in product(range(3),repeat=4):
                            if x+y+z1+j>4:continue
                            ii=(a-2*m-x-y,m+x,m+y);u=2*m-int(typ==3)+z1;v0=2*m-int(typ>=2)+j
                            if min(ii)<=0 or min(J-u,K-v0)<=0:continue
                            v=(ii,(J-u,u),(K-v0,v0))
                            X1=tuple(sum(sum(v[i][j]for j in S)for S in P[i])for i in range(3))
                            if max(X1)>cap:continue
                            shape=tuple(sorted(X1))
                            p0=(a**3+9*a*a+17*a+12)//3 if even else r1(d) - int(typ==3)*(2*d*(d+1)+2*d+1)
                            # Raw lower bounds on ordinary zero drops for
                            # thin variants under separate exact proof.
                            # Only the fully established single-defect
                            # wide and narrow-C prices may claim a win.
                            z0=p0-16*m*(m-1)*(m-2)//6+2*m*(m-1)-(6*m*(m-1)if even else 8*m*m-5*m-6-(4*m if typ>=2 else 0))
                            if z0>=L[a,J,K]:continue
                            U=[score(F,v)for F in z]
                            if any(S!=(a,J,K)for i,(r,S)in enumerate(U)if i in fix):continue
                            old=sum(r for r,S in U);new=sum(min(r,z0)if i in fix else r for i,(r,S)in enumerate(U));cnt+=1;hit+=int(new<old)
                            M=[i for i in fix if z0<U[i][0]]
                            A=R.setdefault(shape,[base[shape],base[shape],None]);A[0]=min(A[0],old)
                            if M:
                                W0=dict(shape=X1,source=f,outer_axes=perm,outer_shape=q,embedding=P,macro_sizes=v,old_stencil=old,leaf_prices=U,changed_leaf_ids=M,leaf_rank=z0,d=d,m=m,typ=typ)
                                b0=max(base[shape]-new, -10**8)
                                if shape not in close or b0>close[shape][0]:close[shape]=(b0,new,W0)
                                if typ<2 and new<A[1]:A[1]=new;A[2]=W0
        if cnt:
            F0.append((f,len(record),cnt,hit));cases+=cnt;local+=hit;print(F0[-1],time.monotonic()-sec,flush=True)
            if len(F0)>=nsrc:break
        if cnt:
            Path('B-E35-CSTAR-OPPOSITE-STAGGERED-MARGINS-partial.json').write_text(json.dumps(sorted(close.values(),key=lambda z:-z[0])[:50],indent=2)+'\n')
    Y=sorted((dict(sorted_shape=S,old=o,rank=n,gain=o-n,**W)for S,(o,n,W)in R.items()if W and n<o),key=lambda j:-j['gain'])
    J=dict(cap=cap,tested=cases,same_stencil_gains=local,strict=len(Y),results=Y,sources=F0,best_same_stencil=sorted(close.values(),key=lambda z:-z[0])[:50],scope='same staggered block embeddings and same exact macro-box split controls on all leaves; fixed injection per outer axis label, no flat outer construction until separately replayed',seconds=time.monotonic()-sec)
    Path(f'B-E35-CSTAR-OPPOSITE-STAGGERED-OUTER-MARGINS-cap{cap}-sources{nsrc}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('results','sources','best_same_stencil')else v[:6]for k,v in J.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 96,int(sys.argv[2])if len(sys.argv)>2 else 24)
