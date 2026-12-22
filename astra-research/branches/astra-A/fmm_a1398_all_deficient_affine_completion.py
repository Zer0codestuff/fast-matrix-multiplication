"""Build exact residual affine family if all three six-pin marginals are deficient."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1334_independent_spectral_pin_replay import readtensor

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
 U=[]
 for h in range(3):
    K=[L[h][i,:].T for i in range(L[h].rows)]
    E0=[project(A,h,K)for A in [*P,T]]
    J0=sorted(set().union(*(A.keys()for A in E0)))
    U+= [[A.get(t,0)for A in E0]for t in J0]
 A=sp.Matrix(U); a,z=A[:,:-1].gauss_jordan_solve(A[:,-1]);x=sp.symbols('p:'+str(len(z)));a=a.subs(dict(zip(z,x)))
 print('linear parameters',len(x),flush=True)
 V=co.defaultdict(lambda:sp.Integer(0),T)
 for c,A in zip(a,P):
    if c:
        for t,z in A.items():V[t]-=c*z
 V={t:sp.expand(z)for t,z in V.items()if z}
 for h in range(3):
    K=[L[h][i,:].T for i in range(L[h].rows)]
    assert not {t:sp.expand(z)for t,z in project(V,h,K).items()if sp.expand(z)}
    G=sp.Matrix.hstack(*L[h].nullspace());a=list(G.T.rref()[1]);V=project(V,h,[sp.eye(9)[:,i]for i in a])
 print('affine support',len(V),flush=True)
 J=[]
 for h in range(3):J.append(L[h].nullspace())
 out=dict(parameters=list(map(str,x)),tensor=[[t,str(z)]for t,z in V.items()])
 with Path('FMM-A1398-all-deficient-affine-completion-result.json').open('x')as file:json.dump(out,file)
if __name__=='__main__':main()
