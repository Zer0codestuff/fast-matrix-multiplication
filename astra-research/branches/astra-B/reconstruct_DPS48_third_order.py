"""Full simultaneous rational second-order lift of the DPS201 quotient tangent."""
from pathlib import Path
from itertools import product,permutations,combinations_with_replacement
from flint import nmod_mat,fmpz_mat
from fractions import Fraction as F
from math import lcm
import numpy as np
import sys,time,json
from reconstruct_DPS48_full_tangent import get_data,physical,mod_pivot,frac

def run(name,P):
    J=json.loads(Path(f'DPS48-FULL-TANGENT-{name}-EXACT-QUOTIENT.json').read_bytes());K=[]
    F0,D=get_data(name);assert D==J['reference_common_denominator'];A,G,place=physical(F0);A=np.array(A,dtype=np.int64)
    fixed=set(J['chart_fixed_indices']);cols=[i for i in range(2304)if i not in fixed];d=len(J['vectors'])
    for S in J['vectors']:
        v=[0]*2304
        for i,x in S:v[i]=int(x)
        assert all(not v[i]for i in fixed);K.append(v)
    # Exact integer convolution, use Python long if any matrix can exceed int64.
    mag=max(abs(x)for S in K for x in S)
    assert 6*48*mag**2*max(abs(x)for V in F0 for W in V for x in W)<2**62,mag
    F0=np.array(F0,dtype=np.int64);K=np.array(K,dtype=np.int64).reshape((d,3,48,16))
    def tensor(U):return np.einsum('ri,rj,rk->ijk',*U,optimize=True)
    P0=json.loads(Path(f'DPS48-FULL-TANGENT-{name}-SECOND-ORDER-EXACT.json').read_bytes())['lifts']
    den=lcm(*(int(R['denominator'])for R in P0));T={}
    for Q in P0:
        X=np.zeros(2304,dtype=np.int64);w=den//int(Q['denominator'])
        for i,v in Q['sparse']:X[i]=int(v)*w
        T[tuple(Q['pair'])]=X.reshape((3,48,16))
    M=list(combinations_with_replacement(range(d),3));Z=[]
    for S in M:
        V=np.zeros((16,16,16),dtype=np.int64)
        for U in set(permutations(S)):V+=den*tensor([K[j,a]for a,j in enumerate(U)])
        for i in sorted(set(S)):
            R=list(S);R.remove(i);R=(F0,K[i],T[tuple(R)])
            for U in permutations((0,1,2)):V+=tensor([R[j][a]for a,j in enumerate(U)])
        Z.append(V.reshape(4096))
    Z=np.array(Z,dtype=np.int64).T
    common=den
    print('cubic columns built',len(M),'RHS denominator',common,flush=True)
    G=np.hstack((A[:,cols],-Z))
    factor_n=len(cols);rank_expected=factor_n-d
    value=None;m=1;sel=None;QQ=[]
    for p in P:
        t0=time.monotonic();B=nmod_mat((G%p).tolist(),p);R,r=B.rref()
        assert r==rank_expected,(p,r,rank_expected)
        piv=[next(i for i in range(factor_n)if R[j,i])for j in range(rank_expected)]
        if sel is None:sel=piv
        else:assert sel==piv
        Y=[[int(R[i,factor_n+j])for i in range(rank_expected)]for j in range(len(M))]
        if value is None:value=Y;m=p
        else:
            c=pow(m,-1,p)
            for x,y in zip(value,Y,strict=True):
                for i,u in enumerate(x):x[i]=u+m*((y[i]-u)*c%p)
            m*=p
        Q0=dict(p=p,rank=r,seconds=time.monotonic()-t0);QQ.append(Q0);print(Q0,flush=True)
    W=[];sc=[]
    for V in value:
        U=[frac(v,m)for v in V];den=lcm(*(x.denominator for x in U));Q=[0]*2304
        for k,x in zip(sel,U,strict=True):Q[cols[k]]=int(x*den)
        W.append(Q);sc.append(den)
    L=fmpz_mat(A.tolist())*fmpz_mat(W).transpose();R=fmpz_mat([[-int(x)*y for x,y in zip(Z[i],sc,strict=True)]for i in range(4096)])
    assert L==R
    S=dict(name=name,variables=d,lifts=[dict(pair=pair,denominator=str(sc[i]*common),sparse=[(j,str(x))for j,x in enumerate(V)if x])for i,(pair,V)in enumerate(zip(M,W,strict=True))],normalized_chart=True,arithmetical_checks=4096*len(M),modular=QQ,scope='all degree-three jets lift over Q simultaneously with the specified exact quadratic lifts, fixed chart, no assertion of higher order')
    Path(f'DPS48-FULL-TANGENT-{name}-THIRD-ORDER-EXACT.json').write_text(json.dumps(S,indent=2)+'\n');print({k:v if k!='lifts'else len(v)for k,v in S.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],list(map(int,sys.argv[2:])))
