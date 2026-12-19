"""Matrix multiplication physical-gauge-only obstruction; exact over Q."""
from pathlib import Path
import contextlib,io,itertools,json
from fractions import Fraction
with contextlib.redirect_stdout(io.StringIO()):
    from audit_D107_public_M425_upper32 import scheme
def mm(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)]for row in A]
def rows(u,a,b):return [u[i*b:(i+1)*b]for i in range(a)]
A,B,C=zip(*( (rows(u,2,4),rows(v,4,5),rows(w,5,2)) for u,v,w in scheme))
S=[[mm(a,b) for b in B]for a in A]
N=len(A)
def tr(X,Y):
    return sum(x*y for row,col in zip(X,zip(*Y)) for x,y in zip(row,col))
T=[[[tr(X,Y) for Y in C] for X in R] for R in S]
def value(indices):
    p=Fraction(1)
    for i,j,k in indices:p*=T[i][j][k]
    return p
def verify(indices):
    from collections import Counter
    assert Counter(i for i,j,k in indices)==Counter(j for i,j,k in indices)==Counter(k for i,j,k in indices)
    p=value(indices)
    if p.denominator%2: return None
    return {'trace_terms':[list(e) for e in indices],'traces':[str(T[i][j][k])for i,j,k in indices],'product':str(p)}
examples=[]
for i,j in itertools.combinations(range(N),2):
    for AX in range(3):
        q=[i]*3;r=[j]*3;q[AX],r[AX]=r[AX],q[AX]
        w=verify([q,r])
        if w:examples.append(w)
n2=len(examples)
for i,j,k in itertools.combinations(range(N),3):
    for b in itertools.permutations((i,j,k)):
        for c in itertools.permutations((i,j,k)):
            z=list(zip((i,j,k),b,c));w=verify(z)
            if w:examples.append(w)
# Compress to best short witness and representative valuation counts.
print('negative balanced 2-cycle examples',n2,'3-cycle examples',len(examples)-n2)
print(examples[:4])
Path('binary425-D112-alphaevolve-mixed-2adic-obstructions.json').write_text(json.dumps({'balanced2_count':n2,'balanced3_count':len(examples)-n2,'examples':examples[:32]},indent=2)+'\n')
