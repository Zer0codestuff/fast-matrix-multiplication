"""Finite exact probe+OR fixture: same S, negative tail-zero dyads, h exact merges."""
from collections import Counter
from itertools import product
import json

def add(A,B,c=1):
    r=dict(A)
    for i,x in B.items():
        r[i]=r.get(i,0)+c*x
        if not r[i]:del r[i]
    return r
def expand(T):
    D=Counter()
    for a,b,c in T:
        for (i,p),(j,q),(z,r) in product(a.items(),b.items(),c.items()):
            D[i,j,z]+=p*q*r
    return {i:x for i,x in D.items() if x}

def model(h,u,active):
    Q=1-u
    X={('u-tie','K'):1,('u-tie','L0'):1,
       ('q-tie','Q'):1,('q-tie','Q0'):1,
       ('or','L0'):u,('or','Q0'):Q}
    Y={('K','du'):u,('L0','du'):1-u,('L0','ct'):1,
       ('Q','dq'):Q,('Q0','dq'):1-Q,('Q0','ct'):1}
    xs={('or','L0'),('or','Q0')}
    ys={('K','du'),('L0','du'),('Q','dq'),('Q0','dq')}
    lat={'K','L0','Q','Q0'}
    probes=[]
    for i in range(h):
        j=('J',i);l=('L',i);m=('M',i)
        a=('a',i);z=('z',i);p=('p',i);b=('b',i);w=('w',i)
        lat.update((j,l,m))
        X[a,'K']=1;X[a,j]=-1;X[a,l]=1
        X[z,'K']=1;X[z,j]=0 if active else -1;X[z,m]=0 if active else 1
        X[p,j]=1 if active else 0;X[p,l]=-1 if active else 0
        xs.update(((z,j),(z,m),(p,j),(p,l)))
        Y[j,'du']=u
        Y[j,b]=1 if active else 0;Y[l,b]=1 if active else 0
        Y[j,w]=1;Y[l,w]=1;Y[m,w]=1
        ys.update(((j,'du'),(j,b),(l,b)))
        probes.append((j,p,b))
    A={a:{('left',a):1} for a in lat}
    B={a:{('right',a):1} for a in lat}
    for (r,a),v in X.items():
        if v:A[a]['leftouter',r]=v
    for (a,d),v in Y.items():
        if v:B[a]['rightouter',d]=v
    if u:
        assert all(not A[a].get(('leftouter',p)) and not B[a].get(('rightouter',b))
                   for a,(j,p,b) in product(lat,probes))
    S0={a:(A[a],B[a],{'central':1}) for a in lat}
    masks=[]
    for r,a in xs:
        masks.append(({('leftouter',r):1},{('right',a):1},add({('xs',r,a):1},{'central':-X[r,a]})))
    for a,d in ys:
        masks.append(({('left',a):1},{('rightouter',d):1},add({('ys',a,d):1},{'central':-Y[a,d]})))
    return S0,masks,probes

def test(h):
    left,lmask,lp=model(h,1,False)
    right,rmask,rp=model(h,0,True)
    base=list(left.values())+lmask
    pos=list(right.values())+rmask
    eq=expand(base)
    assert eq==expand(pos)
    E=[];amended=dict(right)
    all_tail=[(('leftouter',p),('rightouter',b)) for (_,p,_),(_,_,b) in product(lp,lp)]
    zero=0
    for A,B,C in base:
        for p,b in all_tail:
            assert A.get(p,0)*B.get(b,0)==0
            zero+=1
    for i,(j,p,b) in enumerate(rp):
        A,B,C=right[j];c=('C*',i)
        assert A.get(('leftouter',p))==B.get(('rightouter',b))==1
        E.append((A,B,{c:1}))
        amended[j]=A,B,add(C,{c:1})
    aug=expand(base+E)
    short=list(amended.values())+rmask
    assert aug==expand(short)
    assert len(base)==len(short)==len(base+E)-h
    assert {k:v for k,v in aug.items() if k[2] not in {('C*',i) for i in range(h)}}==eq
    return dict(h=h,exact_base_terms=len(base),zero_negative_tail_coefficients=zero,
                exact_start_terms=len(base+E),exact_merged_terms=len(short),
                sparse_augmented_coefficients=len(aug))
print(json.dumps([test(h) for h in (1,2,5,11)],indent=2))
