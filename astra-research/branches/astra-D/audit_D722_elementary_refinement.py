"""Finite exact checks of both-dictionary and opposite-pair carrier routines."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
import json

u=(1,0); v=(0,1)
def av(a,b,t=1):return tuple(x+t*y for x,y in zip(a,b))
def sc(a,t):return tuple(t*x for x in a)
def atom_values(T):
    a,b,c=T
    return tuple(x*y*z for x,y,z in product(a,b,c))
def tensor(S):
    vals=[0]*8
    for T in S.values():
        for i,v in enumerate(atom_values(T)):
            vals[i]+=v
    return tuple(vals)
def apply(S, olds, news, bound=None):
    assert len(olds)<=2 and len(news)<=2
    old=tensor(S)
    for k in olds:del S[k]
    for k,T in news:
        assert k not in S
        assert any(atom_values(T))
        S[k]=T
    keys=[atom_values(z) for z in S.values()]
    assert len(set(keys))==len(keys)
    assert tensor(S)==old
    if bound is not None:assert len(S)<=bound
def carrier(S,pos,neg,other):
    Ap,Bp,Cp=S[pos];Am,Bm,Cm=S[neg];A,B,C=S[other]
    assert all(x+y==0 for x,y in zip(atom_values(S[pos]),atom_values(S[neg])))
    l=Q(5,11);m=Q(7,13)
    b=sc(Bp,l);c=sc(Cp,m)
    Br=av(B,b,-1);Cr=av(C,c,-1)
    w=(A,b,C);w1=(A,b,c)
    wc=(A,b,Cr);wb=(A,Br,C)
    Ap_scaled=sc(Ap,1/(l*m))
    combined=(av(A,Ap_scaled),b,c)
    upper=len(S)+2
    apply(S,[other],[('carrier-b',w),('rest-b',wb)],upper)
    apply(S,['carrier-b'],[('carrying',w1),('rest-c',wc)],upper)
    apply(S,['carrying',pos],[('added',combined)],upper)
    apply(S,['added',neg],[('carrying',w1)],upper)
    apply(S,['carrying','rest-c'],[('carrier-b',w)],upper)
    apply(S,['carrier-b','rest-b'],[(other,(A,B,C))],upper)

def case(cancellation):
    a=Q(-2) if cancellation else Q(5)
    b=Q(7); d=Q(2); e=Q(3); lam=Q(1)
    W=((5,8),(3,2),(4,7))
    S={'raw':((a,b),u,u),'U':(sc(u,d),u,u),'V':(sc(v,e),u,u),'outside':W}
    old=tensor(S);counts=[len(S)]
    apply(S,['raw','U'],[('raw1',((a-lam,b),u,u)),('U',(sc(u,d+lam),u,u))]);counts.append(len(S))
    apply(S,['raw1','V'],[('left-U',(sc(u,a-lam),u,u)),('V',(sc(v,e+b),u,u))]);counts.append(len(S))
    if cancellation:
        carrier(S,'left-U','U','outside')
        assert set(S)=={'V','outside'}
    else:
        apply(S,['left-U','U'],[('U',(sc(u,a+d),u,u))])
        assert set(S)=={'U','V','outside'}
    assert tensor(S)==old and S['outside']==W
    counts.append(len(S))
    return dict(cancellation=cancellation,fixture_counts=counts,max_carrier_extra=2 if cancellation else 0,
                all_schemes_strictly_distinct=True,exact_two_or_smaller_moves=8 if cancellation else 3)
print(json.dumps([case(False),case(True)],indent=2))
