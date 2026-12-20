"""Independent weighted-contraction and capacity proof replay (SymPy/SciPy)."""
import argparse,json,math,collections
from pathlib import Path
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix,zeros
p=argparse.ArgumentParser();p.add_argument('paths',nargs='+');p.add_argument('--tag',required=True);a=p.parse_args()
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
def norm(v):
    g=math.gcd(*v)*(1 if next(x for x in v if x)>0 else -1)
    return g,tuple(int(x)//g for x in v)
def cover(C,n,b):
    # Prove an integer budget impossible by eliminating minimal-additive
    # suballocations of the most violated contraction; no solver import.
    S=sorted(set((tuple(K),r)for K,r in C if r>0),key=lambda p:(-p[1],len(p[0]),p[0]))
    S=[(K,r)for i,(K,r)in enumerate(S)if not any(set(L)<set(K)and u>=r for L,u in S[:i])]
    seen=set()
    def dfs(x,room):
        if x in seen:return True
        if len(seen)>=400000:raise TimeoutError
        seen.add(x)
        D=[(K,r-sum(x[j]for j in K))for K,r in S]
        D=[(K,r)for K,r in D if r>0]
        if not D:return False
        for O in (sorted(D,key=lambda p:(-p[1]/len(p[0]),len(p[0]))),sorted(D,key=lambda p:(-p[1],len(p[0])))):
            J=set();u=0
            for K,r in O:
                if not J.intersection(K):J.update(K);u+=r
            if u>room:return True
        K,k=min(D,key=lambda p:(math.comb(len(p[0])+p[1]-1,p[1]),-p[1]))
        def fills(S,k):
            if len(S)==1:yield (k,);return
            for j in range(k+1):
                for v in fills(S[1:],k-j):yield (j,)+v
        for h in fills(K,k):
            y=list(x)
            for i,j in zip(K,h):y[i]+=j
            if not dfs(tuple(y),room-k):return False
        return True
    try:return dfs((0,)*n,b),len(seen)
    except TimeoutError:return None,len(seen)
allout=[]
for path in a.paths:
 for E in json.load(open(path)):
    ax=E['axis'];u,v=[k for k in range(3)if k!=ax];J=I+E['helpers']
    X=[Matrix([F[k][i]for i in J]) for k in 'uvw']
    X=[x[:,list(x.rref()[1])]for x in X]
    scales,L=zip(*(norm(w)for w in X[ax].tolist()))
    Ys=list(dict.fromkeys(L));assert [list(x)for x in Ys]==E['lines']
    R=[]
    for z in E['cuts']:
        H=[0]*len(Ys)
        for i,j in zip(z['J'],z['y']):H[i]=j
        cf=[scales[i]*H[Ys.index(l)]for i,l in enumerate(L)]
        # For a contraction the coefficient vector belongs to col(X[ax]).
        # Solve directly with its fixed-lines coordinate table.
        assert Matrix(Ys).gauss_jordan_solve(Matrix(H))[0].rows==X[ax].cols
        P=X[u].T*Matrix.diag(*cf)*X[v]
        assert P.rank()==z['rank']
        R.append(P)
    C=[(z['J'],z['rank']-E['external'])for z in E['cuts']]
    for p0 in E['profiles']:
        if not p0['obstruction']:continue
        L=[];M=[]
        for i in p0['saturated_indices']:
            Z=E['cuts'][i]
            assert sum(p0['m'][j]for j in Z['J'])==Z['rank']-1
            L.extend(R[i].T.nullspace());M.extend(R[i].nullspace())
        assert (Matrix.hstack(*L).rank() if L else 0)==R[0].rows or (Matrix.hstack(*M).rank()if M else 0)==R[0].cols
    C=[(j,k) for j,k in C if k>0];n=len(Ys);budget=18-E['external']
    A=np.array([[int(i in j)for i in range(n)]for j,k in C])
    B=np.array([k for j,k in C])
    U=linprog(-B,A_ub=A.T,b_ub=np.ones(n),bounds=(0,None),method='highs')
    D=None;cert=[]
    if U.success:
        z=[Fraction(float(x)).limit_denominator(10000)for x in U.x]
        assert min(z)>=0
        if all(sum(x for x,(j,k)in zip(z,C)if i in j)<=1 for i in range(n)):
            D=sum(x*k for x,(j,k)in zip(z,C))
            cert=[[i,str(x)]for i,x in enumerate(z)if x]
    dfs=None;nodes=None
    if E['external']==0 and (D is None or D<=budget):dfs,nodes=cover(C,n,budget)
    proved=D is not None and D>budget or bool(dfs)
    print(E['helpers'],ax,'e',E['external'],'weights',len(C),'dual',D,'dfs',dfs,nodes,'proved',proved,flush=True)
    allout.append(dict(helpers=E['helpers'],axis=ax,external=E['external'],ranks_replayed=len(R),
                       rational_dual_value=str(D),rational_dual_weights=cert,dfs=dfs,dfs_nodes=nodes,proved=proved))
with Path('FMM-A972-independent-native-line-replay-'+a.tag+'.json').open('x')as file:
    json.dump(allout,file,indent=2);file.write('\n')
print('TOTAL',len(allout),sum(x['proved']for x in allout),flush=True)
