"""Exact duals for global termwise-regular diagonal physical gauge Newton cones."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,json,collections as co
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import fmm_a1237_portal_native_shears as m
N=12+18+306
def constraints(sgn):
    U=[];E=[]
    for i,F in enumerate(m.TAPE):
        for h,U0 in enumerate(F):
            for k,L in U0.items():
                for exp,c in L:
                    row={j:v for j,v in enumerate(exp)if v}
                    if sgn==-1:row[6]=row.get(6,0)-2
                    row[12+6*h+k//6]=-1;row[12+6*((h+1)%3)+k%6]=1
                    if h<2:row[30+2*i+h]=-1
                    else:row[30+2*i]=1;row[31+2*i]=1
                    U.append((i,h,k,exp))
                    E.append({k:v for k,v in row.items()if v})
    U.append(('sign',sgn));E.append({6:sgn})
    M=lil_matrix((len(E),N),dtype='float64')
    for i,row in enumerate(E):
        for j,k in row.items():M[i,j]=k
    return U,E,M.tocsr()
def search(sgn):
    U,E,M=constraints(sgn);N0=M.shape[0]
    masks={}
    for i in range(12):
        for s in (-1,1):
            tgt=np.zeros(N);tgt[i]=s
            sol=linprog(np.zeros(N0),A_eq=M.T,b_eq=tgt,bounds=(0,None),method='highs')
            if sol.success:
                terms=[(j,Q(float(x)).limit_denominator(10000))for j,x in enumerate(sol.x)if x>1e-10]
                if not all(t>0 for _,t in terms):raise ArithmeticError('round positivity')
                val=co.defaultdict(Q)
                for j,t in terms:
                    for k,v in E[j].items():val[k]+=t*v
                if {k:v for k,v in val.items()if v}!={i:s}:
                    import sympy as sp
                    J=[j for j,x in enumerate(sol.x)if x>1e-10]
                    rows=sorted({i}|{k for j in J for k in E[j]})
                    basis,params=sp.Matrix([[E[j].get(k,0)for j in J]for k in rows]).gauss_jordan_solve(sp.Matrix([s if k==i else 0 for k in rows]))
                    assert len(params)==0
                    terms=[(j,Q(w))for j,w in zip(J,basis)if w]
                    assert all(t>0 for _,t in terms)
                    val=co.defaultdict(Q)
                    for j,t in terms:
                        for k,v in E[j].items():val[k]+=t*v
                    assert {k:v for k,v in val.items()if v}=={i:s}
                masks[str((i,s))]=dict(kind='dual',terms=[[U[j],str(t)]for j,t in terms]); continue
            if sol.status!=2:raise ArithmeticError(sol.message)
            # If w_i sign constraint cannot be proved, explicitly get a primal witness (strong alternative).
            W=linprog(np.zeros(N),A_ub=-M,b_ub=np.zeros(N0),
                      A_eq=[tgt],b_eq=[-1],bounds=(None,None),method='highs')
            if not W.success:print('neither returned',i,s,W.message);continue
            R=[Q(float(x)).limit_denominator(10000)for x in W.x]
            assert R[i]*s==-1 and all(sum(v*R[k]for k,v in r.items())>=0 for r in E)
            masks[str((i,s))]=dict(kind='primal',point=list(map(str,R)));print('primal',sgn,i,s,list(map(str,R[:12])),flush=True)
    return masks
def main():
    H={}
    for sgn in (1,-1):
        H[str(sgn)]=R=search(sgn)
        print('sign',sgn,co.Counter(d['kind']for d in R.values()),flush=True)
    with Path('FMM-A1248-full-generic-toric-newton-cone-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
