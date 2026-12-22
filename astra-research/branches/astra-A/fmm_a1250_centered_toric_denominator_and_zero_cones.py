"""Cones centered at t54=+/-1 and the identically-zero slice."""
from fractions import Fraction as Q
import itertools as it,json,collections as co,math
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import fmm_a1237_portal_native_shears as m
N=12+18+306
def transform(center):
    T=[[{}for _ in range(3)]for _ in range(153)]
    for i,W in enumerate(m.TAPE):
        for h,U in enumerate(W):
            for k,L in U.items():
                D=co.defaultdict(Q)
                for e,v in L:
                    if center:
                        for p in range(e[6]+1):
                            ee=(*e[:6],p,*e[7:])
                            D[ee]+=v*math.comb(e[6],p)*center**(e[6]-p)
                    elif not e[6]:D[e]+=v
                if any(D.values()):T[i][h][k]={e:v for e,v in D.items()if v}
    return T
def constraints(center):
    T=transform(center);U=[];E=[]
    for i,F in enumerate(T):
        for h,U0 in enumerate(F):
            for k,L in U0.items():
                for exp in L:
                    row={j:v for j,v in enumerate(exp)if v}
                    if center:row[6]=row.get(6,0)-1
                    row[12+6*h+k//6]=-1;row[12+6*((h+1)%3)+k%6]=1
                    if h<2:row[30+2*i+h]=-1
                    else:row[30+2*i]=1;row[31+2*i]=1
                    U.append((i,h,k,exp))
                    E.append({k:v for k,v in row.items()if v})
    if center:U.append(('sign',1));E.append({6:1})
    M=lil_matrix((len(E),N),dtype='float64')
    for i,row in enumerate(E):
        for j,k in row.items():M[i,j]=k
    return U,E,M.tocsr()
def search(E,M,v):
    tgt=np.array([v.get(i,0)for i in range(N)],dtype='float64')
    N0=M.shape[0]
    sol=linprog(np.zeros(N0),A_eq=M.T,b_eq=tgt,bounds=(0,None),method='highs')
    if sol.success:
        terms=[(j,Q(float(x)).limit_denominator(10000))for j,x in enumerate(sol.x)if x>1e-10]
        def val(A):
            acc=co.defaultdict(Q)
            for i,r in A:
                for k,s in E[i].items():acc[k]+=r*s
            return {k:x for k,x in acc.items()if x}
        if val(terms)!=v:
            import sympy as sp
            J=[j for j,x in enumerate(sol.x)if x>1e-10]
            rows=sorted(v.keys()|{k for j in J for k in E[j]})
            bs,params=sp.Matrix([[E[j].get(k,0)for j in J]for k in rows]).gauss_jordan_solve(sp.Matrix([v.get(k,0)for k in rows]))
            assert len(params)==0
            terms=[(j,Q(x))for j,x in zip(J,bs)if x]
        assert all(t>0 for _,t in terms) and val(terms)==v
        return 'dual',terms
    assert sol.status==2
    P=linprog(np.zeros(N),A_ub=-M,b_ub=np.zeros(N0),A_eq=[tgt],b_eq=[-1],bounds=(None,None))
    assert P.success
    R=[Q(float(x)).limit_denominator(10000)for x in P.x]
    assert sum(R[i]*w for i,w in v.items())==-1 and all(sum(v*R[k]for k,v in r.items())>=0 for r in E)
    return 'primal',R
def main():
    H={}
    for center in (-1,1,0):
        U,E,M=constraints(center);H[str(center)]=R={}
        targets=[{6:-1}] if center else []
        if not center:targets += [{i:s}for i in range(12)if i!=6 for s in (-1,1)]
        for v in targets:
            k,V=search(E,M,v)
            R[str(v)]=dict(kind=k,certificate=([[U[i],str(t)]for i,t in V]if k=='dual' else list(map(str,V))))
            if k=='primal':print(center,v,'primal',list(map(str,V[:30])),flush=True)
        print(center,co.Counter(P['kind']for P in R.values()),flush=True)
    with Path('FMM-A1250-centered-toric-denominator-and-zero-cones-result.json').open('x')as file:
        json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
