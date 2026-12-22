"""Unique six-pin completions with two deficient marginals, and rank-one locus in the paired span."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1334_independent_spectral_pin_replay import readtensor,reductions
from fmm_a1398_all_deficient_affine_completion import main as unused
def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];T=readtensor(H['residual']);S=tables()
 J=json.loads(Path('FMM-A1383-pair-pin-flattening-kernel-constraints-result.json').read_text())
 R=next(r for r in J['classes']if r['absent']==-1)
 E=[{h:sp.Matrix(S[h][i][0])for h,i in W}for W in J['edges']]
 L=[sp.Matrix([[sp.Rational(z)for z in row]for row in W['space']])for W in R['spaces']]
 P=[]
 for i,A in enumerate(E):
    h=next(h for h in range(3)if h not in A)
    for k in range(9):
        V=[list(A[g])if g in A else [int(j==k)for j in range(9)]for g in range(3)]
        P.append({t:sp.prod(V[g][i]for g,i in enumerate(t))for t in it.product(*(list(j for j,z in enumerate(u)if z)for u in V))})
 C0=[]
 for h in range(3):
    K=[L[h][i,:].T for i in range(L[h].rows)]
    E0=[project(A,h,K)for A in [*P,T]]
    J0=sorted(set().union(*(A.keys()for A in E0)))
    C0.append([[A.get(t,0)for A in E0]for t in J0])
 R=[]
 for g,k in it.combinations(range(3),2):
    A=sp.Matrix(C0[g]+C0[k]);a,z=A[:,:-1].gauss_jordan_solve(A[:,-1]);assert not z
    V=co.defaultdict(lambda:sp.Integer(0),T)
    for c,A in zip(a,P):
        if c:
            for t,z in A.items():V[t]-=c*z
    V={t:sp.expand(z)for t,z in V.items()if z}
    for h in (g,k):assert not project(V,h,[L[h][i,:].T for i in range(L[h].rows)])
    U,J0=reductions(V);d=list(map(len,J0));h=3-g-k
    print(g,k,'shape',d,flush=True)
    M=[sp.zeros(d[g],d[k])for _ in range(d[h])]
    for t,z in U.items():M[t[h]][t[g],t[k]]=z
    M0=sp.Matrix([list(A)for A in M]);assert M0.rank()==len(M)
    X=sp.symbols('x:'+str(len(M)));N=sum((x*A for x,A in zip(X,M)),sp.zeros(d[g],d[k]))
    B=sorted({N.extract(i,j).det()for i,j in it.product(it.combinations(range(d[g]),2),it.combinations(range(d[k]),2))}-{0},key=str)
    Q0=sp.groebner(B,*X,domain=sp.QQ,order='grevlex')
    print('rank one ideal',list(map(str,Q0.exprs)),flush=True)
    R.append(dict(deficient=[g,k],operator_slot=h,shape=d,coordinates=J0,opt=[str(v)for v in a],tensor=[[t,str(z)]for t,z in U.items()],groebner=list(map(str,Q0.exprs))))
 with Path('FMM-A1400-two-deficient-unique-completions-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
