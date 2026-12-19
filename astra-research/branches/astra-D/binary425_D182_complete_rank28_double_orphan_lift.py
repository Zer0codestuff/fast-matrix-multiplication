"""Exact rank-32 lift for physical column charts with 28 active and 4 fresh-column terms."""
from binary425_D109_single_axis_tangent import *
from pathlib import Path
import itertools,json
from functools import reduce
from operator import xor
from collections import Counter

def rank1(a,b,n):return sum(b<<(i*n) for i in bits(a))
def xorall(X):return reduce(xor,X,0)
def cap28(T):
    target0=sum(1<<(((i*2+j)*8+j*4+k)*16+4*k+i) for i in range(4) for j in range(2) for k in range(4))
    return xorall(sum(t[2]<<(i*16)for i in bits(rank1(t[0],t[1],8)))for t in T)==target0
def gauge(p,q):
    G=[p,q]; span={0,p,q,p^q}
    for t in (1,2,4,8):
        if t not in span:
            G.append(t);span|={t^x for x in span}
    assert len(G)==4
    I={xorall(G[j]for j in bits(x)):x for x in range(16)}
    A=[sum((sum((a>>(2*j+h))&1 for j in bits(t))%2)<<(2*i+h)for i,t in enumerate(G)for h in range(2))for a in range(256)]
    W=lambda w:sum(I[(w>>(4*k))&15]<<(4*k)for k in range(4))
    return A,W
def eq(P,eqns):
    P=P.copy()
    for x in eqns:
        while x&((1<<56)-1):
            p=(x&((1<<56)-1)).bit_length()-1
            if P[p]:x^=P[p]
            else:P[p]=x;break
        else:
            if x>>56:return None
    return P
def point(P):
    x=0
    for j,p in enumerate(P):
        if p and (((p>>56)^((p&x).bit_count()%2))&1):x|=1<<j
    return x
RHO=[(rank1(c,b,2),b)for c in (1,2,3)for b in (1,2,3)]
def material(T,p1,p2,k1,k2,base,rs,verify_projected=True):
    y=point(base);A,W=gauge(p1,p2)
    U=[]
    for j,(a,b0,w) in enumerate(T):
        b=sum(((b0>>(4*i))&15)<<(5*i) for i in range(2)) | (((y>>j)&1)<<4) | (((y>>(28+j))&1)<<9)
        z=W(w)|(((k1>>j)&1)<<16)|(((k2>>j)&1)<<17)
        U.append((A[a],b,z))
    rhos=[r for r,b in rs]
    for j,(r,b) in enumerate(rs):
        a=next(x for x in range(16)if all(((x&q).bit_count()%2)==(j==k) for k,q in enumerate(rhos)))
        q0=(b&-b).bit_length()-1
        e=0
        for i0 in bits(r):
            i=i0+4
            if i%2==q0:e^=1<<(16+i//2)
        for v,w,z in U:
            assert v<256
            if ((v>>(4))&r).bit_count()%2 and (w>>(5*q0+4))&1:e^=z
        U.append((a<<4,sum(1<<(5*q+4) for q in bits(b)),e))
    assert len(U)==32 and all(all(v)for v in U)
    if verify_projected:assert calc(U)==target
    else:
        expected_old=calc([(A[a],sum(((b0>>(4*i))&15)<<(5*i) for i in range(2)),W(w)) for a,b0,w in T])
        tail=sum(1<<(((i*2+j)*10+j*5+4)*20+16+i) for i in range(4) for j in range(2))
        assert calc(U)==(expected_old^tail)
    return U
def test(T,verify_projected=True):
    assert len(T)==28 and (not verify_projected or cap28(T))
    _,K,dim=solve_lin([rank1(a,b,8)for a,b,w in T],0)
    if dim!=26:return {'status':'wrong_AB_dimension','rank_AB':dim}
    assert len(K)==2
    P=[0]*56;counts=Counter()
    for p1,p2 in itertools.permutations(range(1,16),2):
      A,C=gauge(p1,p2)
      a=[A[x] for x,y,z in T];w=[C(z)|(((K[0]>>j)&1)<<16)|(((K[1]>>j)&1)<<17)for j,(x,y,z)in enumerate(T)]
      H=[[sum(1<<j for j in range(28)if (a[j]>>i)&(w[j]>>q)&1)for q in range(20)]for i in range(8)]
      Y=eq(P,[(H[i][w0]<<(28*j)) ^ (int(j==i%2 and w0==16+i//2)<<56)
             for i in range(4) for j in range(2) for w0 in range(20)])
      if Y is None:counts['failed_P_restriction']+=1;continue
      counts['valid_P_restriction']+=1
      F=[]
      for rho,b in RHO:
        l={1:2,2:1,3:3}[b]
        L=[xorall(H[i+4][w0]for i in bits(rho))for w0 in range(20)]
        E1=[xorall(x<<(28*j)for j in bits(l))for x in L]
        G=eq(Y,E1)
        if G is not None:F.append((rho,b,E1))
      counts['admissible_rhos']+=len(F)
      if len(F)<4:continue
      for I in itertools.combinations(F,4):
        q=[r for r,b,e in I]
        if len(set(xorall(q[j]for j in bits(m))for m in range(16)))!=16:continue
        counts['rank1_bases']+=1
        J=eq(Y,itertools.chain.from_iterable(e for r,b,e in I))
        if J is None:continue
        U=material(T,p1,p2,K[0],K[1],J,[(r,b)for r,b,e in I],verify_projected)
        return {'status':'EXACT','terms':U,'orphan_basis':[p1,p2],'kernel':K,'residual_basis':q,'counts':counts}
    assert counts['valid_P_restriction']+counts['failed_P_restriction']==210
    return {'status':'excluded','counts':counts}
def read(P):
    L=P.read_text().splitlines();i=0
    while i<len(L):
        l=L[i].split();i+=1
        if l[0]!='CHART':continue
        s,v,r=map(int,l[1:]);assert r==28
        T=[tuple(map(int,t.split()))for t in L[i:i+r]];i+=r
        yield s,v,T
if __name__=='__main__':
    import sys
    M=[];seen=set()
    for p in (Path('binary425-D181-rank28-physical-column-projection-D142.log'),Path('binary425-D181-rank28-physical-column-projection-D166.log')):
        for s,v,T in read(p):
            k=tuple(sorted(T))
            if k not in seen:
                M.append((p.name,s,v,T));seen.add(k)
    a,b=map(int,sys.argv[1:3]);P=Path(f'binary425-D182-rank28-exact-complete-{a}-{b}.jsonl')
    print('unique charts',len(M),'interval',a,b,flush=True)
    C=Counter()
    with P.open('w')as f:
        for i,(p,s,v,T)in enumerate(M[a:b],a):
            z=test(T);z.update({'chart':i,'source_ids':[p,s,v]});C[z['status']]+=1
            print(json.dumps(z),file=f,flush=True)
            if z['status']=='EXACT':
                Path('binary425-D182-RANK32-PHYSICAL-LIFT-EXACT.json').write_text(json.dumps(z,indent=2)+'\n')
                print('EXACT RANK',len(z['terms']),z['chart'],flush=True);break
            if i%10==9:print('checked',i+1,dict(C),flush=True)
    print('done',C,flush=True)
