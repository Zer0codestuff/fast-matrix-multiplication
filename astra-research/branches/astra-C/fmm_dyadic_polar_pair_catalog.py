"""Audit two-pole rational rank23 schemes by explicit reduction of their cancelling pair."""
import argparse,sys,tarfile,json
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from fmm_dyadic_catalog_tangent import term,bits,verify,tangent

def pow2(k):
    return Q(2**k) if k>=0 else Q(1,2**(-k))

def bit(q):
    p=Q(q)
    return p.numerator*pow(p.denominator,-1,2)%2

def reduce(a):return sum(bit(x)<<i for i,x in enumerate(a))

def norm(Z,vol,piv=None):
    if piv is None:piv=[next(i for i in bits(m)) for m,d in vol]
    H=[];s=Q(1)
    for X,i in zip(Z,piv):
        X=list(map(Q,X));p=X[i];assert p;s*=p
        H.append([x/p for x in X])
    return s,H,piv

def two_terms(Z,W,D,E,k):
    s,A,I=norm(Z,D);t,B,_=norm(W,E,I)
    s*=pow2(k);t*=-pow2(k)
    a=reduce(A[0]);b=reduce(A[1]);c=reduce(A[2])
    d=bit((t-s)/pow2(k))
    der=[reduce([(y-x)/pow2(k) for x,y in zip(P,Q0)]) for P,Q0 in zip(A,B)]
    der[0]^=a*d
    T=[(der[0],b,c),(a,der[1],c),(a,b,der[2])]
    return T,[a,b,c],der

def merges(S):
    S=[z for z in S if all(z)]
    i=0
    while i<len(S):
        hit=False
        A=S[i]
        for j in range(i):
            B=S[j];diff=[v for v in range(3) if A[v]!=B[v]]
            if len(diff)>1:continue
            if len(diff)==0:S=S[:j]+S[j+1:i]+S[i+1:]
            else:
                d=diff[0];U=list(B);U[d]^=A[d]
                S[j]=tuple(U);S.pop(i)
            i=0;hit=True;break
        if not hit:i+=1
    return S

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    F=Path(a.out);o=[];hits=[];C=Counter()
    with tarfile.open(fileobj=sys.stdin.buffer,mode='r|gz') as h:
        for m in h:
            if not (m.isfile() and '/schemes/' in m.name and m.name.endswith('.json') and m.name.endswith('_Q.json')):continue
            J=json.loads(h.extractfile(m).read());U=[J[k] for k in 'uvw']
            rows=list(zip(*U));norms=[tuple(map(term,r)) for r in rows]
            vals=[sum(d for q,d in r) for r in norms]
            ii=[j for j,v in enumerate(vals) if v<0];C['read_rational']+=1
            if len(ii)!=2:continue
            i,j=ii;k=-vals[i];assert vals[j]==-k
            T,base,diff=two_terms(rows[i],rows[j],norms[i],norms[j],k)
            reg=[tuple(q for q,d in a) for a,v in zip(norms,vals) if v==0]
            S0=[r for r in T if all(r)]+reg
            verify(S0)
            S=merges(S0);assert len(S)>=23;verify(S)
            c=sum(d not in (0,b) for d,b in zip(diff,base))
            C['two_polar']+=1;C[f'combined_{len(S)}']+=1;C[f'transverse_{c}']+=1
            if c==3:
                # The actual tangent triple survives unchanged if only
                # regular terms merge; else search all resulting 23 triples.
                r=merges(reg)
                if len(r)==20:
                    H=T+r;assert len(H)==23;verify(H);assert tangent(H)
                    hits.append(dict(src=m.name,terms=H,pattern=tangent(H)))
                elif len(r)==21:
                    o.append(dict(src=m.name,polar=ii,order=k,tangent=T,regular=r))
            if len(S)==23 and tangent(S):hits.append(dict(src=m.name,terms=S,pattern=tangent(S)))
            if C['two_polar']%200==0:
                print(dict(C),len(hits),flush=True)
                F.write_text(json.dumps(dict(counts=C,hits=hits,seeds24=o,done=False)))
    F.write_text(json.dumps(dict(counts=C,hits=hits,seeds24=o,done=True),indent=2));print(dict(C),len(hits),flush=True)
