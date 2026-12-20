"""Exact Schur elimination of the remaining 18-dimensional rigid pencil."""
import itertools,json
from pathlib import Path
import sympy as sp
A=json.load(open('FMM-A1193-rigid-pencil-binary-and-signed-p0.json'))
E=sp.Matrix(A['matrix_basis']).T
x=sp.symbols('a b c d e f g h i j k l m n o p s t')
a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,s,t=x
M=(E*sp.Matrix(x)).reshape(15,11)
def Schur(Y,rows,cols):
    Y=Y.copy()
    if rows[1]==15:
        Y=Y.col_join(Y[6,:]-Y[10,:])
    P=Y[rows,cols]
    z=P.det()
    assert z in (1,-1)
    Q=Y -Y[:,cols]*P.adjugate()*Y[rows,:]/z
    return [sp.expand(q)for q in Q if sp.expand(q)]
def handle(S,T,rows,cols):
    D=M.subs({s:S,t:T})
    L=Schur(D,rows,cols)
    B=sp.groebner(L,*x[:-2],order='grevlex',domain=sp.QQ)
    N=sp.groebner(list(B),*x[:-2],order='lex',domain=sp.QQ)
    print(S,T,list(N),flush=True)
    return list(N)
L=handle(1,0,[3,15],[10,4]);R=handle(0,1,[4,7],[2,7])
# Exact mixed exhibit, proven in the note by rational row comparison using only s,t≠0.
mix={a:0,b:0,c:0,d:0,e:s-t,f:0,g:-s,h:0,i:-t,j:s,k:0,l:t,m:-t,n:s-t,o:-t,p:s-t}
B=M.subs(mix)
Ym=B[[3,4],[10,2]];assert sp.expand(Ym.det())==s*t
assert all(not sp.expand(q)for q in B*Ym.det()-B[:,[10,2]]*Ym.adjugate()*B[[3,4],:])
# Join the two axis solutions if a pencil has only one mixed rank-two slope.
xS=M.subs({s:1,t:0});xT=M.subs({s:0,t:1})
yz=sp.symbols('A0:16');vt=list(yz)
X0=sp.symbols('B0:16');ut=list(X0)
L0=dict(zip(x[:-2],vt));R0=dict(zip(x[:-2],ut))
# Mixed slopes are arbitrary nonzero ratios. Multiplying the respective axis
# forms by s,t preserves their affine parameter family structure. Solve residual
# equality explicitly after computing the axis normal forms.
varS=[r for r in x[:-2]if all(not (q-r).is_constant() for q in L)]
def axis(fm,eq):
    so=sp.linsolve(eq,x[:-2]);assert len(so)==1
    v=next(iter(so));return fm.subs(dict(zip(x[:-2],v)),simultaneous=True),v
J,js=axis(xS,L);K,ks=axis(xT,R)
D1=J.subs(dict(zip(x[:-2],vt)),simultaneous=True)
D2=K.subs(dict(zip(x[:-2],ut)),simultaneous=True)
eq=[sp.expand(z) for z in s*D1+t*D2-B]
C=sp.linear_eq_to_matrix(eq,[*vt,*ut])
# Every homogeneous allowed variation for s and t must cancel in their shared.
# The difference spaces are independently recovered from the two exact axis normal forms.
sampleS=B.subs({s:1,t:0});sampleT=B.subs({s:0,t:1})
DS=sp.Matrix([D1.diff(z).reshape(165,1).T.tolist()[0] for z in vt if D1.diff(z)!=sp.zeros(15,11)]).T
DT=sp.Matrix([D2.diff(z).reshape(165,1).T.tolist()[0] for z in ut if D2.diff(z)!=sp.zeros(15,11)]).T
assert DS.rank()+DT.rank()==DS.row_join(DT).rank()
assert all(not sp.expand(q.subs(mix).subs({s:1,t:0})) for q in L)
assert all(not sp.expand(q.subs(mix).subs({s:0,t:1})) for q in R)
# Canonical row spaces for any two distinct slopes are disjoint: prove the
# 4×4 block rank is full when comparing (s,t) and (u,v) with sv−tu≠0.
u0,v0=sp.symbols('u0 v0')
row0=B[3,:];row1=B[4,:]
R4=sp.Matrix.vstack(row0,row1,row0.subs({s:u0,t:v0},simultaneous=True),row1.subs({s:u0,t:v0},simultaneous=True))
target=(s*v0-t*u0)**2
J4=next(J for J in itertools.combinations(range(11),4)if sp.expand(R4[:,list(J)].det()-target)==0 or sp.expand(R4[:,list(J)].det()+target)==0)
print('canonical 4x4',J4,sp.factor(R4[:,list(J4)].det()),'axis variation dims',DS.rank(),DT.rank(),flush=True)
with Path('FMM-A1195-exact-rigid-pencil-rank2-slopes.json').open('x')as file:
    json.dump(dict(t_is_zero=list(map(str,L)),s_is_zero=list(map(str,R)),
                   mixed={str(k):str(v)for k,v in mix.items()},axis_variation=[DS.rank(),DT.rank()],
                   independent_row_minor_columns=J4,minor=str(sp.factor(R4[:,list(J4)].det()))),file,indent=2);file.write('\n')
