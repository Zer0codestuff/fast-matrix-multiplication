"""Look for a third exact DPS201 parameter by transporting a fixed-B pencil."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from flint import nmod_mat
import numpy as np
import sys,time,json
from scout_DPS48_mixed_intertwiner import load
from scout_DPS48_F37_curve_arithmetic import ref,values
from construct_DPS48_fixed_leg_linear_lead import blocks,target
from reconstruct_DPS48_full_tangent import get_data
p=65521
def fm(z):return z.numerator*pow(z.denominator,-1,p)%p
def tensor_jac(A,B,C):
    U=np.zeros((4096,1536),dtype=np.int64)
    for r,(a,b,c) in enumerate(zip(A,B,C,strict=True)):
        for j,k in product(range(16),repeat=2):
            if b[j] and c[k]:
                ix=16*j+k+256*np.arange(16);jx=r*16+np.arange(16);U[ix,jx]=int(b[j])*int(c[k])%p
        for i,j in product(range(16),repeat=2):
            if a[i] and b[j]:
                ix=256*i+16*j+np.arange(16);jx=768+r*16+np.arange(16);U[ix,jx]=int(a[i])*int(b[j])%p
    return U
def main():
    H=list(load());name,W=H[3];assert name[:2]==('F37',3)
    J=json.loads(Path('DPS48-FIXED-LEG-LINEAR-LEAD-201.json').read_bytes());R=next(T for T in J if T['ray']==3)
    F0,D=get_data('201')
    Cdot=[[F(x,D) if isinstance(x,int) else F(x)/D for x in V]for V in R['linear_direction']]
    C1=[[fm(v)for v in U]for U in Cdot]
    out=[];t0=time.monotonic()
    for q in (F(0),F(2,7),F(1,3),F(-1,4)):
        A,B,C=[[list(map(fm,V))for V in U]for U in values(W,q)]
        K=[]
        for t in (0,1,2,-1):
            Z=[[(x+t*y)%p for x,y in zip(U,V,strict=True)]for U,V in zip(C,C1,strict=True)]
            M=blocks(Z,B);T=target(2,0,1,1)
            M1=[[x%p for x in U]+V for U,V in zip(M,T,strict=True)]
            K.append(nmod_mat(M1,p).rank())
        Jc=tensor_jac(A,B,C)
        M=nmod_mat(Jc.tolist(),p);R,k=M.rref()
        del M,Jc
        V=dict(q=str(q),fixed_B_tangent=1536-k,constant_C_lead_ranks=K,prime=p)
        out.append(V);print(V,time.monotonic()-t0,flush=True)
        Path('DPS48-F37-FIXED-B-TRANSVERSE-SCOUT.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
