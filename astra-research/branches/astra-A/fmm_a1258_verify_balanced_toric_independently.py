"""Verification-only independent exact trace-word and physical-order determinant replay."""
from functools import lru_cache
from collections import defaultdict, Counter
from fractions import Fraction as Q
import itertools as it,json,ast,math,gzip
from pathlib import Path
from fmm_a1251_verify_newton_certificates_independent import expanded
ZERO=(0,)*12
def es(a,b):return tuple(i+j for i,j in zip(a,b))
@lru_cache(None)
def allbanks(center):
    A=defaultdict(list)
    for (i,h,k,e),c in expanded(center).items():
        A[i,h,k//6].append((k%6,e,c))
    return A
@lru_cache(None)
def trace(center,i,j,v):
    D=allbanks(center)
    I=[j if v>>h&1 else i for h in range(3)]+[i if v>>h&1 else j for h in range(3)]
    result=defaultdict(Q)
    for r in range(6):
        S={(r,ZERO):Q(1)}
        for step,i in enumerate(I):
            T=defaultdict(Q)
            for (p,e),a in S.items():
                for q,f,b in D[i,step%3,p]:
                    if step!=5 or q==r:T[q,es(e,f)]+=a*b
            S={k:v for k,v in T.items()if v}
        for (c,e),v in S.items():
            assert c==r;result[e]+=v
    return {e:v for e,v in result.items()if v}
def verify_balanced():
    H=json.loads(Path('FMM-A1257-unit-monomial-robust-cone-result.json').read_text())
    K=Counter(); polys={}
    for c in H:
        ctr=c['center'];sgn=c['sign']; off=6*(bool(ctr) or sgn==-1)*(2 if not ctr else 1)
        expected={(j,s)for j in range(12) if not(ctr==0 and j==6) for s in (-1,1)}
        if sgn==1 and ctr in (None,1):expected.remove((6,-1))
        assert set(map(ast.literal_eval,c['proofs']))==expected
        for key,V in c['proofs'].items():
            R=defaultdict(Q)
            for w,B,q in V:
                q=Q(q);assert q>0
                if B is None:
                    assert w==['sign',sgn] and ctr!=0
                    a=[0]*12;a[6]=sgn
                else:
                    P=trace(ctr,*w)
                    assert P=={tuple(e):Q(t)for e,t in B}
                    supports={e[:6]+e[7:]for e in P}
                    assert len(supports)==1
                    (e,)=supports
                    a=[*e[:6],(max if sgn==-1 else min)(x[6]for x in P)-off,*e[6:]]
                    if ctr is None and sgn==1:polys[tuple(w)]=P
                for j,v in enumerate(a):R[j]+=q*v
            j,s=ast.literal_eval(key);assert {j:v for j,v in R.items()if v}=={j:s}
        K[str((ctr,sgn))]=len(c['proofs'])
    # Independently certify the only possible zeros of the coefficient polynomial when ord t54=0.
    def fact(a,b,c):
        L=defaultdict(Q)
        for i,j in it.product(range(a+1),range(b+1)):L[i+j+c]+=math.comb(a,i)*(-1)**(a-i)*math.comb(b,j)
        return {k:v for k,v in L.items()if v}
    identities=Counter()
    for P in polys.values():
        U={e[6]:v for e,v in P.items()}
        s=U[max(U)]
        H={j:v/s for j,v in U.items()}
        root=next((x for x in ((6,6,0),(6,5,0),(7,6,1))if fact(*x)==H),None)
        assert root, H
        identities[root]+=1
    print('balanced exact duals',K,'distinct word expansions',trace.cache_info().currsize,'noncentral scalar factors',identities,flush=True)
def verify_order():
    H=json.loads(Path('FMM-A1255-balanced-physical-order-result.json').read_text())
    p=1000033
    for z in (0,1):
        D0=expanded(z)
        lowest={}
        terms=defaultdict(dict)
        for (i,h,k,e),v in D0.items():
            r=e[6]
            b=(i,h)
            if b not in lowest or lowest[b]>r:lowest[b]=r
        for (i,h,k,e),v in D0.items():
            b=(i,h)
            if e[6]==lowest[b]:terms[b][k]=terms[b].get(k,0)+v/((-2)**(z!=0))
        assert all(sum(lowest[i,h]for h in range(3))==3*int(z!=0)for i in range(153))
        for h,L in enumerate(H[str(z)]):
            rows=[]
            for w,P in L:
                U={}
                if not w:U={7*i:1 for i in range(6)}
                else:
                    assert len(w)==1
                    i=w[0];A,B,C=[terms[i,(h+j)%3]for j in range(3)]
                    for a,b,c in it.product(A,B,C):
                        if a%6==b//6 and b%6==c//6:
                            k=a//6*6+c%6;U[k]=U.get(k,0)+A[a]*B[b]*C[c]
                assert {k:v for k,v in U.items()if v}=={k:Q(v)for k,v in P}
                rows.append([int(Q(U.get(k,0)).numerator*pow(Q(U.get(k,0)).denominator,-1,p))%p for k in range(36)])
            assert len(rows)==36
            for i in range(36):
                k=next(j for j in range(i,36)if rows[j][i])
                rows[i],rows[k]=rows[k],rows[i]
                for j in range(i+1,36):
                    x=rows[j][i]*pow(rows[i][i],-1,p)%p
                    rows[j]=[(a-x*b)%p for a,b in zip(rows[j],rows[i])]
    print('six 36×36 physical order determinants verified independently mod',p,flush=True)
if __name__=='__main__':verify_balanced();verify_order()
