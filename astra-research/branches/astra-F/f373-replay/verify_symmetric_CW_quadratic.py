from itertools import product
from pathlib import Path
from fractions import Fraction as F
import sys,json
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import eye,inv,mm,mv,tr
def normed(w,d):
    B=(1-d**3)/w; eta=2*B-w*B**2
    R=[[F(i==j)-B for j in range(w)] for i in range(w)]
    pts=[[F(0)]*w]+eye(w)+[[eta]*w]
    pts=[mv(inv(R),p) for p in pts]
    L=[(w*eta-1)/(-eta)]+[F(1)]*w+[-1/eta]
    r=d*d
    G=1/(L[-1]*(r-r**3))
    gs=[G]+[F(0)]*w+[r*G]
    assert sum(a*g for a,g in zip(L,gs))==1
    assert sum(a*g**3 for a,g in zip(L,gs))==0
    S=sum(a*g*g for a,g in zip(L,gs))
    assert S
    ctr=[sum(a*g*g*p[j] for a,g,p in zip(L,gs,pts))/S for j in range(w)]
    assert sum(L)==0
    return L,[[F(1)]+[u-v for u,v in zip(P,ctr)]+[g] for P,g in zip(pts,gs)]

count=0;cases=0
for w in range(1,13):
    D=w+2
    for d in (F(1,2),F(-2,3),F(2),F(3,5)):
        weights,rows=normed(w,d)
        for i,j,k in product(range(D),repeat=3):
            degree=sum(0 if x==0 else 2 if x==D-1 else 1 for x in (i,j,k))
            value=sum(l*row[i]*row[j]*row[k] for l,row in zip(weights,rows))
            if degree==2:
                I=[u for u in (i,j,k) if u]
                assert value==(I==[D-1] or len(I)==2 and I[0]==I[1]<=w)
            elif degree in (0,1,5,6):
                assert value==0
            if (i,j,k)==(0,D-1,D-1):assert value
            count+=1
        cases+=1

cosquare=0
for D,n in ((3,3),(4,3),(5,5),(6,3),(8,7),(9,9)):
    order=list(range(1,n))+[0]+list(range(n,D))
    U=[[F(1)]*D]+[eye(D)[i]for i in range(1,D)]
    W=[[F(7 if i<n else i+7)*int(i==j) for j in range(D)]for i in range(D)]
    P=[[F(int(i==order[j])) for j in range(D)]for i in range(D)]
    S=mm(mm(mm(U,W),tr(P)),tr(U))
    C=mm(S,inv(tr(S)))
    expected=mm(mm(U,mm(tr(P),tr(P))),inv(U))
    assert C==expected and C!=eye(D)
    p=eye(D)
    for _ in range(n):p=mm(p,C)
    assert p==eye(D)
    cosquare+=D*D
r=dict(status='PASS',cases=cases,coefficients=count,cosquare_coefficients=cosquare)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
