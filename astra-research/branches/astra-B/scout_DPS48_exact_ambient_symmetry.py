"""Lift frozen-support projective transports to exact rational ambient automorphisms."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import json,time,sys
from flint import fmpq_mat,fmpq,nmod_mat
from scout_DPS48_F37_curve_arithmetic import ref
from construct_DPS48_partial_projector_curve import trace,term
from construct_DPS48_two_parameter_surface import mat,vec
from projective_public import primitive
from reconstruct_DPS48_full_tangent import get_data,physical,froze
from scout_DPS48_partial_stabilizer import solve
from slp_tools import tensor_ok

def frame(A,B):
    X=[]
    for r,(a,b) in enumerate(zip(A,B,strict=True)):
        for i in range(16):
            Z=[0]*(256+len(A));Z[16*i:16*i+16]=a;Z[256+r]=-b[i];X.append(Z)
    N=256+len(A)
    p=65521
    if nmod_mat([[int(x.numerator)*pow(int(x.denominator),-1,p)%p for x in map(F,R)]for R in X],p).rank()==N:return None,0
    R,k=mat(X).rref();piv=[next(i for i in range(N)if R[j,i])for j in range(k)]
    if not N-k:return None,N-k
    B0=[]
    for j in set(range(N))-set(piv):
        X=[0]*N;X[j]=1
        for a,b in enumerate(piv):X[b]=-R[a,j]
        Q=fmpq_mat(16,16,X[:256]);B0.append(Q)
        if Q.rank()==16:return Q,N-k
    Q=sum(B0,fmpq_mat(16,16))
    if Q.rank()==16:return Q,N-k
    return None,N-k
def run():
    D=Path('../astra-F/rank48-public');j='4x4x4_48_201'
    R=json.loads((D/(j+'_residual_8cube.json')).read_bytes());J=json.loads((D/(j+'_ambient_mode_permutation_transports.json')).read_bytes())
    X0=trace(list(zip(*ref,strict=True)))
    def sig(U):return tuple(primitive(tuple(map(F,V)))[0]for V in U)
    T0={sig(U):r for r,U in enumerate(X0)};Y={i:T0[sig(X)]for i,X in zip(R['frozen_ids'],R['frozen_tensor_factorization'],strict=True)}
    fterm=[term(U)for U in X0];JQ=json.loads(Path('DPS48-FULL-TANGENT-201-EXACT-QUOTIENT.json').read_bytes())
    Basis=[]
    for R0 in JQ['vectors']:
        A0=[0]*2304
        for i,x in R0:A0[i]=int(x)
        Basis.append(A0)
    # First find exact maps; no assume a binary transport lifts.
    out=[];tm=time.monotonic()
    filt=list(map(int,sys.argv[1])) if len(sys.argv)>1 else None
    for M in J['mode_transports']:
        if filt is not None and M['mode_permutation']!=filt:continue
        pp=M['mode_permutation'];tr=M['transpose_all_modes']
        for n,K in enumerate(M['preserve_frozen_transports']):
            co=[(Y[int(i)],Y[int(j)])for i,j in K['anchor_permutation'].items()]
            P=[];H=[]
            for a,b in enumerate(pp):
                U=[];V=[]
                for i,j in co:
                    W=X0[i][b]
                    if tr:W=[W[4*(k%4)+k//4]for k in range(16)]
                    U.append(W);V.append(X0[j][a])
                L,k=frame(U,V);P.append(L);H.append(k)
            E=dict(perm=pp,transpose=tr,candidate=n,spaces=H)
            if all(Q is not None for Q in P):
                F1=[]
                for Z in X0:
                    W=[]
                    for a,b in enumerate(pp):
                        U=Z[b]
                        if tr:U=[U[4*(k%4)+k//4]for k in range(16)]
                        W.append(tuple(vec(P[a]*mat([[x]for x in U]))))
                    F1.append(W)
                q=[T0.get(sig(U),-1)for U in F1];Q=[term(U)for U in F1]
                E.update(matched=sum(i!=-1 for i in q))
                if sorted(q)==list(range(48)):
                    # Each arrow may have an overall scale. Its product must
                    # be common to all terms for a valid full isotopy.
                    w=[Q[r][1]/fterm[i][1]for r,i in enumerate(q)]
                    E.update(weight_support=sorted(set(map(str,w))))
                    if len(set(w))==1:
                        P[2]=P[2]*fmpq(w[0].denominator,w[0].numerator)
                        E.update(exact=True,slot_permutation=q,matrices=[[[str(A[i,j])for j in range(16)]for i in range(16)]for A in P])
            out.append(E);print({k:v for k,v in E.items()if k not in ('matrices','slot_permutation')},time.monotonic()-tm,flush=True)
            if all(Q is not None for Q in P) or n%20==0:Path('DPS48-EXACT-AMBIENT-SYMMETRIES'+(''.join(map(str,filt))if filt else '')+'.json').write_text(json.dumps(out,indent=2)+'\n')
    Path('DPS48-EXACT-AMBIENT-SYMMETRIES'+(''.join(map(str,filt))if filt else '')+'.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run()
