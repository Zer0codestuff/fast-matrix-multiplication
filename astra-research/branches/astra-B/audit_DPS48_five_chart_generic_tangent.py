"""Determine ambient tangent rank at physical DPS five-chart specializations."""
from pathlib import Path
from fractions import Fraction as F
import json,time,sys
from flint import fmpq,fmpq_mpoly_ctx,nmod_mat,fmpq_mat
from construct_DPS48_two_parameter_surface import mat,vec
from slp_tools import tensor_ok
import numpy as np
from itertools import product

p=65521;ctx=fmpq_mpoly_ctx.get(('s','t','u','w'))
def mp(N):return ctx.from_dict({tuple(g):fmpq(x)for *g,x in N})
def fm(x,p):return int(x.numerator)*pow(int(x.denominator),-1,p)%p
def mm(A,p):
    return nmod_mat([[fm(x,p)for x in R]for R in A],p)
def diff(H,L,P,Q,s,v):
    D=mp(H['denominator']);g=D(*s);A=[[[mp(U)for U in R]for R in Q0]for Q0 in H['numerators']]
    I=fmpq_mat(16,16)
    for i in range(16):I[i,i]=1
    V0=I+(1/v-1)*P;V1=I+(v-1)*Q
    X=[[[f(*s)/z for f in R]for R in W]for W,z in zip(A,(1,1,g),strict=True)]
    V=[W[:]for W in X]
    V[0]=[list((V0*fmpq_mat(16,1,R)).entries())if r in L else R for r,R in enumerate(X[0])]
    V[1]=[list((V1*fmpq_mat(16,1,R)).entries())if r in L else R for r,R in enumerate(X[1])]
    der=[]
    for j in range(4):
        R=[[[f.derivative(j)(*s)/z for f in R]for R in W]for W,z in zip(A,(1,1,g),strict=True)]
        d=D.derivative(j)(*s)/g
        R[2]=[[a-b*d for a,b in zip(X,Y,strict=True)]for X,Y in zip(R[2],V[2],strict=True)]
        R[0]=[list((V0*fmpq_mat(16,1,Q0)).entries())if r in L else Q0 for r,Q0 in enumerate(R[0])]
        R[1]=[list((V1*fmpq_mat(16,1,Q0)).entries())if r in L else Q0 for r,Q0 in enumerate(R[1])]
        der.append([v for W in R for Q0 in W for v in Q0])
    R0=[list((-P/(v*v)*fmpq_mat(16,1,R)).entries())if r in L else [0]*16 for r,R in enumerate(X[0])]
    R1=[list((Q*fmpq_mat(16,1,R)).entries())if r in L else [0]*16 for r,R in enumerate(X[1])]
    der.append([x for W in (R0,R1,[[0]*16]*48) for R in W for x in R])
    return V,der
def matrices(A,p):
    V=np.asarray([[[fm(x,p)for x in R]for R in Q]for Q in A],dtype=np.int64)
    J=np.zeros((4096,2304),dtype=np.int64)
    ix=np.arange(16)
    for r in range(48):
        X,Y,Z=V[:,r,:]
        for j,k in product(range(16),repeat=2):
            J[256*ix+16*j+k,16*r+ix]=Y[j]*Z[k]%p
            J[256*j+16*ix+k,768+16*r+ix]=X[j]*Z[k]%p
            J[256*j+16*k+ix,1536+16*r+ix]=X[j]*Y[k]%p
    # Orbit derivs over Fp, same exact tensor action.
    from reconstruct_DPS48_full_tangent import physical
    _,G,_=physical(V.tolist())
    return nmod_mat(J.tolist(),p),nmod_mat(G,p)
def run(cap):
    H=json.loads(Path('DPS48-FIVE-PARAMETER-CHART-EXACT.json').read_bytes());P,Q=[mat(X)for X in json.loads(Path('DPS48-F37-PROJECTOR-SURFACE-EXACT.json').read_bytes())['projectors']]
    L=set(json.loads(Path('DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json').read_bytes())['partial_slots']);tm=time.monotonic();O=[]
    for J in H['samples'][:cap]:
        U=list(map(fmpq,J['parameters']));X,Y=diff(H,L,P,Q,U[:4],U[4])
        A,G=matrices(X,p);r=A.rank();g=G.rank();Gy=nmod_mat(G.tolist()+[[fm(x,p) for x in W]for W in Y],p);h=Gy.rank()
        assert A*Gy.transpose()==nmod_mat(4096,149,[0]*(4096*149),p)
        item=dict(params=J['parameters'],prime=p,rank=r,orbit_rank=g,orbit_plus_five=h,quotient_upper=2304-r-g)
        print(item,time.monotonic()-tm,flush=True);O.append(item)
        Path('DPS48-FIVE-CHART-GENERIC-TANGENT.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 1)
