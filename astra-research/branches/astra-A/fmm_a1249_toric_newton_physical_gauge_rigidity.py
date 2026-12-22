"""Rigidity of the physical diagonal gauge in the remaining generic Newton cone."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,json,collections as co
import numpy as np
from scipy.optimize import linprog
from fmm_a1248_full_generic_toric_newton_cone import constraints,N
D=json.loads(Path('FMM-A1248-full-generic-toric-newton-cone-result.json').read_text())
assert sum(t['kind']=='dual'for t in D['1'].values())==23
assert sum(t['kind']=='dual'for t in D['-1'].values())==24
U,E,M=constraints(1)
allowed=[6,*range(12,N)];A=M[:,allowed]
E=[{k:v for k,v in r.items()if k in allowed}for r in E]
def norm(j):
    k,h=divmod(j,6);return 12+6*k,12+j
def main():
    H={}
    for j in range(18):
        if not j%6:continue
        a,b=norm(j)
        for t in (1,-1):
            tgt=np.array([t*((v==b)-(v==a))for v in allowed],dtype='float64')
            Y=linprog(np.zeros(len(E)),A_eq=A.T,b_eq=tgt,bounds=(0,None),method='highs')
            if Y.success:
                terms=[(j,Q(float(x)).limit_denominator(10000))for j,x in enumerate(Y.x)if x>1e-10]
                acc=co.defaultdict(Q)
                for k,r in terms:
                    for z,v in E[k].items():acc[z]+=r*v
                if {k:v for k,v in acc.items()if v}!={a:-t,b:t}:
                    import sympy as sp
                    J=[j for j,x in enumerate(Y.x)if x>1e-10]
                    rows=sorted({a,b}|{k for j in J for k in E[j]})
                    basis,params=sp.Matrix([[E[j].get(k,0)for j in J]for k in rows]).gauss_jordan_solve(sp.Matrix([t*((k==b)-(k==a)) for k in rows]))
                    assert len(params)==0
                    terms=[(j,Q(w))for j,w in zip(J,basis)if w]
                    assert all(r>0 for _,r in terms)
                    acc=co.defaultdict(Q)
                    for k,r in terms:
                        for z,v in E[k].items():acc[z]+=r*v
                assert {k:v for k,v in acc.items()if v}=={a:-t,b:t}
                H[str((j,t))]=dict(kind='dual',terms=[[U[j],str(r)]for j,r in terms])
            else:
                print(j,t,Y.status,Y.message,flush=True)
                assert Y.status==2
                P=linprog(np.zeros(len(allowed)),A_ub=-A,b_ub=np.zeros(len(E)),A_eq=[tgt],b_eq=[-1],bounds=(None,None))
                assert P.success
                R=dict(zip(allowed,[Q(float(w)).limit_denominator(10000)for w in P.x]))
                assert R[b]*t-R[a]*t==-1 and all(sum(v*R[k]for k,v in row.items())>=0 for row in E)
                print('non-scalar physical weights',list(map(str,[R[z]for z in allowed[:19]])),flush=True)
                H[str((j,t))]=dict(kind='primal',point=list(map(str, R.values())))
    print(co.Counter(x['kind']for x in H.values()),flush=True)
    with Path('FMM-A1249-toric-newton-physical-gauge-rigidity-result.json').open('x')as file:
        json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
