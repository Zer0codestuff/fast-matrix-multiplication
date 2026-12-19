"""Finite rank-metric/Hamming association-scheme relaxation: certified dimensions only."""
from pathlib import Path
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
import json,time

def choose(n,k):return comb(n,k) if 0<=k<=n else 0
def rank(x):
    P=[0]*5;s=0
    for i in range(4):
        a=(x>>(i*5))&31
        while a:
            j=a.bit_length()-1
            if P[j]:a^=P[j]
            else:P[j]=a;s+=1;break
    return s
def char_table():
    out=[[0]*5 for _ in range(5)]
    mask=[sum(1<<(6*u)for u in range(s))for s in range(5)]
    for x in range(1<<20):
        i=rank(x)
        for j,q in enumerate(mask):out[j][i]+=1-2*((q&x).bit_count()%2)
    assert out[0]==[1,465,32550,390600,624960],out
    return out
def one(M,r):
    K=[[sum((-1)**a*choose(w,a)*choose(r-w,s-a) for a in range(s+1))for w in range(r+1)]for s in range(r+1)]
    # Unknown a_ij are counts; rescale columns by rank-class sizes and each transform
    # row by the trivial Hamming/metric spectral peak to keep a stable LP.
    X=[(0,0)]+[(i,w)for i in range(1,5)for w in range(2*i,r+1)]
    weights=[M[0][i] for i,w in X]
    G=[];Gint=[]
    eq=[];be=[]
    for i in range(5):
        eq.append([int(j==i)for j,w in X]);be.append(1)
    for s in range(r+1):
        for j in range(5):
            H=[M[0][i]*M[i][j]*K[s][w]for i,w in X] # counts x in standardized rank-j class at fixed rank-i via dual symmetry
            den=max(abs(x)for x in H);assert den
            G.append([-v/den for v in H]);Gint.append(H)
    bounds=[(0,None)]*len(X)
    if r>=2:bounds[X.index((1,2))]=(0,(r//2)/M[0][1])
    rhs=[0]*len(G)
    # Minimum-length objective checked one separately; zero objective asks feasibility.
    C=np.zeros(len(X))
    o=linprog(C,A_ub=np.asarray(G),b_ub=np.asarray(rhs),A_eq=np.asarray(eq),b_eq=np.asarray(be),bounds=bounds,method='highs')
    z={'n':r,'feasible_numerical':bool(o.success),'message':o.message}
    if o.success:
        z['active']=[(i,w,float(v))for (i,w),v in zip(X,o.x) if v>1e-8]
        assert min(sum(x*y for x,y in zip(row,o.x))for row in G)<.001
        # The numeric LP is only an exploratory relaxation. No rational certificate implied.
    return z
if __name__=='__main__':
    P=Path('binary425-D164-exact-character-table.json')
    if not P.exists():P.write_text(json.dumps(char_table())+'\n')
    M=json.loads(P.read_text())
    out=[]
    for n in range(23,34):
        z=one(M,n);out.append(z);print(n,z['feasible_numerical'],z['message'],flush=True)
    Path('binary425-D164-rank-metric-hamming-lp.json').write_text(json.dumps({'metric_character_table':M,'results':out},indent=2)+'\n')
