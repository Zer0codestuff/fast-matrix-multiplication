"""Re-derive shared cut functionals and verify two exact physical minor identities."""
import itertools,json
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
F=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
B=json.load(open('FMM-A1179-bridge-rank2-residues.json'))
H=json.load(open('FMM-A1181-bridge-active-degree-three-p103.json'))
def rq(X): return sp.Matrix(X).applyfunc(sp.Rational)
def cols(V,n):return sp.Matrix.hstack(*V)if V else sp.zeros(n,0)
def comp(X):return cols(X.nullspace(),X.cols).T
def ff(M):return fmpq_mat([[str(v)for v in l]for l in M.tolist()])
def rk(M):return ff(M).rref()[1]
S=rq(A['S'])
Q=list(map(rq,F['quotient_functionals']))
W=[P*S for P in Q]
n=S.cols
assert all(rk(U)==U.rows for U in W)
N=[comp(U)for U in W]
triples=[]
for I in itertools.combinations(range(len(Q)),3):
    K=sp.Matrix.vstack(*[N[i]for i in I])
    j=n-rk(K)
    if j:triples.append([I,j,K])
assert len(triples)==1 and triples[0][:2]==[(9,10,11),1]
I,_,K=triples[0]
c=K.nullspace()[0].T
# Each physical cut functional pulls back the same nonzero coefficient c on S.
D=[]
for i in I:
    t=W[i].T.gauss_jordan_solve(c.T)[0]
    h=t.T*Q[i]
    assert h*S==c
    D.append(h)
C=sp.Matrix(B['K_in_L']).T
E=sp.Matrix(G['lattice_basis']).T
assert E*C==sp.Matrix(B['bridge_basis']).T
L=sp.Matrix.vstack(D[0]-D[1],D[0]-D[2])
assert rk(L)==2 and rk(C)==21 and L*C==sp.zeros(2,21)
v=B['active'];p=H['target']
assert v[p]==1
assert rk(sp.Matrix.vstack(D[0]*C,sp.Matrix([v])))==1
V=sp.eye(C.cols)
for i,x in enumerate(v):
    if i!=p:V[p,i]=-int(x)
P=E*C*V
x=sp.symbols('x:'+str(P.cols));t=x[p]
assert D[0]*C*V[:,p] != sp.zeros(1,1)
M=(P*sp.Matrix(x)).reshape(15,11)
I,J=[1,3,10],[2,6,10]
U,V0=[1,3,6],[4,6,10]
f=sp.expand(M[I,J].det())
g=sp.expand(M[U,V0].det())
assert f and g
assert any(sp.expand(s0*f+s1*g-t**3)==0 for s0,s1 in itertools.product((1,-1),repeat=2))
assert not any(v[i]for i in range(len(v))if i!=p and V[p,i]!=-v[i])
D0=dict(cuts=list(triples[0][0]),common_coeff=[str(a)for a in c],functional_values=[str(x)for x in D[0]*C],
         form_0=[[I,J],str(f)],form_1=[[U,V0],str(g)],first_minor=[[str(x)for x in r]for r in M[I,J].tolist()],
         second_minor=[[str(x)for x in r]for r in M[U,V0].tolist()],forbidden_coordinate=p,
         minimum_outside_L=3)
with Path('FMM-A1182-independent-two-exterior-rank2-bridge.json').open('x')as file:
    json.dump(D0,file,indent=2);file.write('\n')
print(D0,flush=True)
