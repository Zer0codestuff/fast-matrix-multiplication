"""Small exact provenance tree and arbitrary-leg common-factor grouping for D88 public comparator."""
from collections import Counter,defaultdict
from itertools import product,combinations,accumulate
from fractions import Fraction as F
from math import lcm,prod
from functools import lru_cache as memo
from pathlib import Path
import json,time,sys,gzip,hashlib
from audit_D43_materialize_dyadic_6d_witness import D0 as D,E,atom,orient,outer_mats,save,kron,composed,check
from audit_D65_joint_all_axes_coordinate_descent import prices,shape
from audit_D57_materialize_missing_axis_shear import emit
from audit_D41_public_leaf_export import normal
from verify_tensor import read as brent

def clipping(S,T,W):
    return [tuple(min(max(W[j][i//S[(j+1)%3]]for i,c in U[j]),max(W[j][i%S[j]]for i,c in U[(j-1)%3]))for j in range(3))for w,U in T]
def groups(S,T,W,by=None):
    P=clipping(S,T,W);R=[]
    def dims(j,G):return tuple((sum if i==j else max)(P[k][i]for k in G)for i in range(3))
    if by is None:
        for j in range(3):
            U=defaultdict(list)
            for i,(w,X)in enumerate(T):
                z=X[(j+1)%3];s=z[0][1];U[tuple((a,F(x,s))for a,x in z)].append(i)
            for G in U.values():
                for k in range(2,len(G)+1):
                    for H in combinations(G,k):
                        q=dims(j,H);p=sum(prices[shape(P[h])]for h in H)-prices[shape(q)]
                        if p>0:R.append((p,j,H,q,sum(1<<g for g in H)))
        I=[]
        for i,(_,_,_,_,m) in enumerate(R):
            A=[j for j,(n,L)in enumerate(I)if n&m];X=[i]
            for j in reversed(A):
                n,L=I.pop(j);m|=n;X.extend(L)
            I.append((m,X))
        use=[]
        for m,K in I:
            @memo(None)
            def rec(j,m):
                if j==len(K):return 0,()
                k=K[j];v,_j,_h,_q,n=R[k];u=rec(j+1,m)
                if m&n:return u
                a,b=rec(j+1,m|n);return max(u,(v+a,(k,*b)))
            best,B=rec(0,0);use.extend(R[j][1:4]for j in B)
    else:
        use=[(j,tuple(H),dims(j,H))for j,H,_q,*_ in by]
        assert all(tuple(x[2])==y[2]for x,y in zip(by,use,strict=True))
    seen=set()
    for j,H,q in use:assert seen.isdisjoint(H);seen.update(H)
    use.extend((2,(i,),P[i])for i in range(len(T))if i not in seen)
    return use,P

def mapped(S,T,R,W,G,d,H,P):
    O=[list(accumulate((0,*x)))for x in W];ret=[];e=(d+1)%3;f=(e+1)%3
    D0=[0]+list(accumulate(P[i][d]for i in G))
    p0=T[G[0]][1][e];u={i:F(v,p0[0][1])for i,v in p0};WG={}
    for i in G:
        w,T0=T[i];g=T0[e][0][1];assert dict((i,F(v,g))for i,v in T0[e])==u;WG[i]=w*g
    for j in range(3):
      k=(j+1)%3;M=[]
      for a,b in product(range(H[j]),range(H[k])):
        w=1
        if j==e:L=u.items()
        else:
            c=a if j==d else b;t=next(i for i in range(len(G))if D0[i]<=c<D0[i+1]);v=G[t];X=P[v]
            if j==d:a-=D0[t]
            else:b-=D0[t]
            if a>=X[j] or b>=X[k]:M.append(());continue
            L=T[v][1][j];w=WG[v]if j==f else 1
        Q0=[]
        for h,c in L:
            u0,v0=divmod(h,S[k]);z=F(c)*w
            if a<W[j][u0]and b<W[k][v0]:Q0.append(((O[j][u0]+a)*R[k]+O[k][v0]+b,z))
        M.append(tuple(Q0))
      ret.append(M)
    return ret

def exact_emit(Y,Z):
    DD=[lcm(*(y.denominator for U in M for j,y in U))for M in Z];O=[ [tuple((i,int(x*d))for i,x in Q)for Q in M]for d,M in zip(DD,Z,strict=True)];den=prod(DD)
    return ((w/den,X) for w,X in emit(Y,O,True))

def count_plan(S,T,W,leaf,by):
    R=tuple(map(sum,W));K,P=groups(S,T,W,by);local={};out=[];J=[]
    for d,G,H in K:
        if H not in local:local[H]=leaf(H)
        Y,pr=local[H];Z=mapped(S,T,R,W,G,d,H,P);n0=0
        # Each B/C factor can vanish only after index embeddings; exact partial
        # coefficient accumulation tests this without creating a huge archive.
        DD=[lcm(*(y.denominator for U in M for j,y in U))for M in Z];M0=[ [tuple((i,int(x*d))for i,x in Q)for Q in Z0]for d,Z0 in zip(DD,Z,strict=True)]
        for w,U in Y:
            for V,M in zip(U,M0,strict=True):
                C=defaultdict(int)
                for i,x in V:
                    for j,y in M[i]:C[j]+=x*y
                if not any(C.values()):break
            else:n0+=1
        z=dict(missing_axis=d,group=G,shape=H,nominal=len(Y),active=n0,source=pr);J.append(z);print(z,flush=True)
    total=sum(z['active']for z in J);N=dict(shape=R,nominal=sum(z['nominal']for z in J),active=total,leaves=J)
    (D/'audit_D88_public_baseline_structurally_active_result.json').write_text(json.dumps(N,indent=2)+'\n');print({k:v for k,v in N.items()if k!='leaves'},flush=True)
    return N
def produce(stem,S,T,W,leaf,by=None,target=None):
    R=tuple(map(sum,W));K,P=groups(S,T,W,by);local={};out=[];J=[]
    for d,G,H in K:
        if H not in local:local[H]=leaf(H)
        Y,pr=local[H];Z=mapped(S,T,R,W,G,d,H,P);n0=len(out);out.extend(exact_emit(Y,Z));J.append(dict(missing_axis=d,group=G,shape=H,nominal=len(Y),active=len(out)-n0,source=pr))
    r=sum(z['nominal']for z in J);assert target is None or r==target,(stem,r,target)
    p=D/('x'.join(map(str,R))+f'_m{len(out)}_Q_{stem}.txt.gz');sha=save(p,R,len(out),out)
    V=dict(shape=R,nominal=r,active=len(out),artifact=p.name,sha256_uncompressed=sha,children=J);(D/(p.name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(V,indent=2)+'\n');print({k:v for k,v in V.items()if k!='children'},flush=True)
    return R,out,p
def primary(name):
    import re
    J=next(z for z in json.loads((D.parents[2]/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')==name);S=tuple(J['format'])
    def cr(s):
        if ','in s:
            a,b=map(int,s.split(','))
        else:
            assert len(s)==2,s;a,b=map(int,s)
        return a-1,b-1
    def terms(s,p):
        s=s.replace(' ','').replace('*','');pattern=rf'([+-]?)([0-9]*(?:\.[0-9]+)?(?:/[0-9]+)?){p}(\d+(?:,\d+)?)';G=re.findall(pattern,s)
        assert s==''.join(a+b+p+c for a,b,c in G),(s,G)
        Q=defaultdict(F)
        for a,b,c in G:Q[c]+=(-1 if a=='-'else 1)*F(b or 1)
        return {k:v for k,v in Q.items()if v}
    T=[]
    for i,s in enumerate(J['multiplications']):
        m,a,b=re.fullmatch(r'm(\d+)\s*=\s*\(([^()]*)\)\s*\*\s*\(([^()]*)\)',s).groups();assert int(m)==i+1
        T.append([{cr(k):v for k,v in terms(a,'a').items()},{cr(k):v for k,v in terms(b,'b').items()},{}])
    for s in J['elements']:
        c,e=s.replace(' ','').split('=');i,j=cr(c[1:])
        for w,v in terms(e,'m').items():T[int(w)-1][2][j,i]=v
    Z=[]
    for U in T:
        w=F(1);V=[]
        for j,R in enumerate(U):
            q,fs=normal((a*S[(j+1)%3]+b,z)for (a,b),z in R.items());assert q;w*=q;V.append(fs)
        Z.append((w,tuple(V)))
    assert len(Z)==J['rank'];check(S,Z);return S,Z
def inspect():
    for R,S,q in [('6x11x18','known/section11/2x3x11-r55-perminov_ZT-af163c4.json',(2,11,3)),('6x12x24','known/section8/2x4x8-r51-perminov_ZT-4f864e0.json',(2,4,8))]:
        G=(3,1,6)if q==(2,11,3)else(3,3,3);P=[[b]*a for a,b in zip(q,G)];H,U=orient(primary(S),q);X,_=groups(H,U,P);Y=Counter(shape(z)for d,g,z in X);print(R,len(U),[(k,n,prices[k])for k,n in Y.items()],sum(prices[k]*n for k,n in Y.items()),flush=True)
if __name__=='__main__':inspect()
