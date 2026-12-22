from itertools import product
from pathlib import Path
import json

def add(a,b):return a^b
def mul(a,b):
    f=0
    while b:
        l=b&-b;b^=l;f^=a<<(l.bit_length()-1)
    return f
def accum(xs):
    a=0
    for x in xs:a^=x
    return a
def v(a):return (a&-a).bit_length()-1 if a else float('inf')
def d(u,v):return accum(mul(x,y) for x,y in zip(u,v))

count=0; jac=0
for k in range(2,101):
    a=(k+1)//2
    s=1<<a; e=1<<k; c=mul(s,s^e)
    U=(s,s^e)
    pts=[(u,u*w) for u,w in product(U,range(2))]
    rows=[(1,u,y,mul(y,y))for u,y in pts]
    I=[tuple(int(i==j) for j in range(4))for i in range(4)]
    tables=[[None]*4 for _ in range(4)]
    for i in range(4):tables[0][i]=tables[i][0]=I[i]
    tables[1][1]=(c,e,0,0)
    tables[1][2]=tables[2][1]=tables[2][2]=I[3]
    for i in (1,2):tables[i][3]=tables[3][i]=(0,0,c,e)
    tables[3][3]=(0,0,mul(e,c),mul(e,e)^c)
    for i,j in product(range(4),repeat=2):
        for row in rows:
            assert d(tables[i][j],row)==mul(row[i],row[j])
            count+=1
    # Telescoping determinant for P=X^2+eX+c,Q=Y^2+XY:
    # B_a(X,Y)=(X+a_u+e)(Y+a_v+a_u), evaluated on nodes.
    for ai,bi in pts:
        J=mul(e,ai)
        assert v(J)==k+a
        for uj,vj in pts:
            B=mul(uj^ai^e,vj^bi^ai)
            assert B==(J if (ai,bi)==(uj,vj) else 0)
            jac+=1
    assert min(v(e),v(c),v(mul(e,c)),v(mul(e,e)^c))>=k
r=dict(status='PASS',orders=99,exact_product_evaluations=count,jacobian_selector_checks=jac)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
