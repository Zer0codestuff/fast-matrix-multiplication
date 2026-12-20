"""Simultaneous cubic obstruction after the exact degree-two DPS201 lift."""
from pathlib import Path
from itertools import permutations,combinations_with_replacement
from flint import nmod_mat
from fractions import Fraction as F
import numpy as np
import sys,time,json
from reconstruct_DPS48_full_tangent import get_data,physical

def run(name,p):
    J=json.loads(Path(f'DPS48-FULL-TANGENT-{name}-EXACT-QUOTIENT.json').read_bytes());K=[]
    T=json.loads(Path(f'DPS48-FULL-TANGENT-{name}-SECOND-ORDER-EXACT.json').read_bytes())
    F0,D=get_data(name);assert D==J['reference_common_denominator'];A,G,place=physical(F0);A=np.array(A,dtype=np.int64)%p
    fixed=set(J['chart_fixed_indices']);cols=[i for i in range(2304)if i not in fixed];d=len(J['vectors'])
    for S in J['vectors']:
        v=[0]*2304
        for i,x in S:v[i]=int(x)%p
        K.append(np.array(v,dtype=np.int64).reshape((3,48,16)))
    P={}
    for Q in T['lifts']:
        v=[0]*2304;inv=pow(int(Q['denominator']),-1,p)
        for i,x in Q['sparse']:v[i]=int(x)*inv%p
        P[tuple(Q['pair'])]=np.array(v,dtype=np.int64).reshape((3,48,16))
    F0=np.array(F0,dtype=np.int64)
    def tensor(U):return np.einsum('ri,rj,rk->ijk',*U,optimize=True)
    M=list(combinations_with_replacement(range(d),3));Z=[];t0=time.monotonic()
    for S in M:
        Q=np.zeros((16,16,16),dtype=np.int64)
        for V in set(permutations(S)):Q+=tensor([K[j][a]for a,j in enumerate(V)])
        for i in sorted(set(S)):
            R=list(S);R.remove(i);R=(F0,K[i],P[tuple(R)])
            for U in permutations((0,1,2)):Q+=tensor([R[j][a]for a,j in enumerate(U)])
        Z.append((Q.reshape(4096)%p).tolist())
    print('cubic columns ready',len(Z),'seconds',time.monotonic()-t0,flush=True)
    Q=np.asarray(Z,dtype=np.int64).T
    B=nmod_mat(np.hstack((A[:,cols],Q)).tolist(),p);R,r=B.rref();base=len(cols)-d
    G=[]
    for i in range(base,r):
        assert all(not R[i,j]for j in range(len(cols)))
        G.append([(*M[h],int(R[i,len(cols)+h]))for h in range(len(M))if R[i,len(cols)+h]])
    S=dict(name=name,p=p,variables=d,cubic_monomials=len(M),cubic_obstruction_dim=len(G),equations=G,seconds=time.monotonic()-t0,scope='canonical quadratic lifts, fixed all quadratic free coordinates at zero; a zero space gives simultaneous degree-three lift modulo p; nonzero can depend on chart choice unless exact second obstruction vanishes (here verified)')
    Path(f'DPS48-FULL-TANGENT-{name}-CUBIC-p{p}.json').write_text(json.dumps(S,indent=2)+'\n');print({k:v if k!='equations'else [len(e)for e in v]for k,v in S.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521)
