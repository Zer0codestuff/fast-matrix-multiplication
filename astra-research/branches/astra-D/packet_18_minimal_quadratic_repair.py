"""Find sparsest exact second-order repairs for the non-flip tangents."""
from itertools import combinations,product
from fractions import Fraction as Q
from pathlib import Path
import math,json
import numpy as np
from flint import fmpz_mat
from packet_18_second_order import fm,arr
from packet_18_exact_infinitesimal_lifts import rational_chart,from_entries,tensor_coeffs,prod,pos,mod,T,sha

def piv(A):
    if not A.shape[1]:return []
    X,r=fm(A%mod).rref()
    return [next(i for i in range(X.ncols()) if int(X[j,i])) for j in range(r)]

def proj(F,keep,Y):
    q=piv(F)
    if not q:return Y.copy()%mod
    S=F[:,q]%mod
    r=piv(S.T)
    A=S[r,:]
    if not len(r):return Y.copy()%mod
    W=arr(fm(A).solve(fm(Y[r,:]%mod)))
    return (Y-S@W)%mod

def Z0(L,A,den):
    K=[]
    for j,k,h in L:
        U=A[j].copy();U[k]=np.zeros(len(U[k]),dtype=np.int64);U[k][h]=den if k==2 else 1
        K.append(prod(*U).ravel())
    return np.array(K,dtype=np.int64).T

def exact_solve(H,y):
    ps=piv(H);S=H[:,ps];r=piv(S.T)
    if not r:return None
    d=fmpz_mat(len(r),len(ps),S[r,:].ravel().tolist())
    v=fmpz_mat(len(r),1,y[r].tolist())
    o=d.solve(v)
    u=[Q(str(o[i,0])) for i in range(len(r))]
    den=math.lcm(*(x.denominator for x in u))
    if (S@np.array([int(a*den) for a in u],dtype=object)!=y.astype(object)*den).any():return None
    return {i:v for i,v in zip(ps,u) if v}

def main():
    den,A=rational_chart()
    V=json.load(open('packet_18_tangent_quotient_result.json'))['extra_tangent_witnesses_mod_prime']
    L=pos();K=Z0(L,A,den);S0=np.array([j for j,k,h in L])
    O=[]
    for j,v in enumerate(V[:2]):
        D=from_entries(v,den,A);U=tensor_coeffs(A,D);target=-U[2].ravel()
        us=sorted({z for (z,k,h),i in v})
        Sel=np.flatnonzero(np.isin(S0,us));F=K[:,Sel]
        Qz=proj(F,Sel,np.concatenate([K,target[:,None]],axis=1))
        cols=[np.flatnonzero(S0==i) for i in range(len(T))]
        valid=[];stats={}
        for d in range(4):
            N=0;good=0
            for h in combinations([i for i in range(len(T)) if i not in us],d):
                R=np.concatenate([cols[i] for i in h]) if h else np.array([],dtype=np.int64)
                H0=Qz[:,R];p=proj(H0,R,Qz[:,-1,None])
                N+=1
                if p.any():continue
                J=np.concatenate([Sel,R]);z=exact_solve(K[:,J],target)
                if z is None:continue
                YY={L[J[i]]:v for i,v in z.items()}
                valid.append(dict(additional_terms=h,repair=[(x,str(y)) for x,y in sorted(YY.items())]))
                good+=1
            stats[d]=dict(tested=N,exact_solutions=good)
            print(j,stats[d],flush=True)
            if good:break
        O.append(dict(direction=j,original_terms=us,screen=stats,repairs=valid))
        Path('packet_18_minimal_quadratic_repair_result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
