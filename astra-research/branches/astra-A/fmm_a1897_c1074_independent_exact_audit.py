import json
from itertools import product
from sympy import eye, zeros, Matrix, I, sqrt, Rational
from pathlib import Path
E = eye(3)
vec = lambda m: Matrix([m[i,j] for i,j in product(range(3),repeat=2)])
target = Matrix.hstack(vec(E), *(vec(E[:,i]*E[:,j].T-E[:,j]*E[:,i].T) for i,j in [(0,1),(0,2),(1,2)]))
real = []
for i,j,s in [(0,1,1),(1,2,1),(0,2,2)]:
    a,b=E[:,i]+s*E[:,j],E[:,i]-s*E[:,j]
    real.extend([(a,b),(b,a)])
def witness(dyads):
    D = Matrix.hstack(*(vec(x*y.T) for x,y in dyads))
    C, params = D.gauss_jordan_solve(target)
    assert not params.rows and (D*C-target).applyfunc(lambda a:a.expand()) == zeros(9,4)
    return C
short = witness(real)
def jcol(a,b,c):
    return Matrix([a[i]*b[j]*c[k] for i,j,k in product(range(4),range(3),range(3))])
def jac(dyads, coefs):
    cols=[]
    for r,(b,c) in enumerate(dyads):
        a=coefs[r,:].T
        cols.extend(jcol(e,b,c) for e in eye(4).columnspace())
        cols.extend(jcol(a,e,c) for e in E.columnspace())
        cols.extend(jcol(a,b,e) for e in E.columnspace())
    J=Matrix.hstack(*cols)
    _,p=J.rref()
    assert len(p)==36
    return {'size':list(J.shape),'columns':list(p),'det':str(J[:,list(p)].det())}
six=jac(real,short)
complex5=[]
for i,j,A,B in [(1,2,1,sqrt(2)*I),(0,2,I,I),(0,1,I*sqrt(2),1)]:
    # First/last pairs represent positive/negative diagonal forms, middle represents indefinite.
    if (i,j)==(0,2): A,B=I,I
    if (i,j)==(0,1): A,B=I*sqrt(2),1
    # A² and -B² are the indicated two nonzero diagonals.
    b,c=A*E[:,i]+B*E[:,j],A*E[:,i]-B*E[:,j]
    complex5.extend([(b,c),(c,b)])
complex5=complex5[:5]
complex_short=witness(complex5)
# Independent search for an explicit full-rank real rank-five witness, fixed deterministic seeds.
import random
rng=random.Random(1897)
for trial in range(10):
    dyads=[tuple(Matrix([rng.randint(-2,2) for _ in range(3)]) for _ in range(2)) for _ in range(5)]
    coefs=Matrix(5,4,[rng.randint(-2,2) for _ in range(20)])
    try: five=jac(dyads,coefs)
    except AssertionError: continue
    five.update(trial=trial,dyads=[[[int(z) for z in v] for v in d] for d in dyads],
                coefs=[[int(z) for z in coefs.row(k)] for k in range(5)])
    break
else: raise AssertionError('no open rank-five witness')
out={'six':six,'short_real':[[str(z) for z in short.row(k)] for k in range(6)],
     'explicit_complex_five_reconstruction': True, 'five':five}
with Path('FMM-A1897-C1074-independent-audit-result.json').open('x') as h:
    json.dump(out,h,indent=2)
print(six, five)
