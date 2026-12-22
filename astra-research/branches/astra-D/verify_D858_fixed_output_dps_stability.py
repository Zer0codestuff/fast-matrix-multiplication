#!/usr/bin/env python3
"""Exact joint scalar/lane-amplitude Hessians at the DPS fixed-W arc base."""
import json,hashlib
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import numpy as np
from flint import fmpq_mat
from verify_D858_fixed_output_dps_tangent import ints
from verify_D823_DPS48_stochastic_rounding_variance import load

def main():
    j=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_text())['jet_coefficients']
    v=np.zeros((48,32),dtype=np.int64)
    for i,x in j[0]['entries']:v.reshape(-1)[i]=x
    (U,du),(V,dv),(W,dw)=map(ints,zip(*load()));A=np.stack([z.reshape(48,4,4)for z in [U,V,W]])
    dA=np.stack([z.reshape(48,4,4)for z in [v[:,:16],v[:,16:],np.zeros((48,16),np.int64)]])
    n=(A*A).sum(axis=(2,3));sc=du**2*dv**2*dw**2
    gens=[]
    for i in range(3):
        for j,k in list(combinations(range(4),2))+[(j,j)for j in range(3)]:
            X=np.zeros((3,4,4),dtype=np.int64)
            if j==k:X[i,j,j]=1;X[i,3,3]=-1
            else:X[i,j,k]=X[i,k,j]=1
            gens.append(X)
    D=np.array([np.stack([X[i]@A[i]-A[i]@X[(i+1)%3]for i in range(3)])for X in gens])
    g=(D*A).sum(axis=(3,4))*2;gt=(dA*A).sum(axis=(2,3))*2
    g0=np.concatenate([g,gt[None,:,:]])
    dp=sum(g0[:,i]*n[(i+1)%3]*n[(i+2)%3]for i in range(3))
    assert np.count_nonzero(dp.sum(axis=1))==0
    p=np.prod(n,axis=0);H=[];F=[]
    for q,w in product(range(28),repeat=2):
        c=0
        if q==w==27:c=800*sc
        else:
            X=dA if q==27 else D[q];Y=dA if w==27 else D[w]
            for i in range(3):
                a,b=[j for j in range(3)if j!=i]
                c+=4*np.sum((X[i]*Y[i]).sum(axis=(1,2))*n[a]*n[b])
                for j in (a,b):c+=np.sum(g0[q,i]*g0[w,j]*n[3-i-j])
        H.append(Q(int(c),sc))
        F.append((Q(int(c),2)-sum(Q(int(a)*int(b),4*int(m))for a,b,m in zip(dp[q],dp[w],p)))/sc)
    def schur(X):
        A=fmpq_mat(27,27,[str(X[28*i+j])for i,j in product(range(27),repeat=2)])
        assert A.det()!=0 and all(A[i,j]==A[j,i]for i,j in product(range(27),repeat=2))
        # Rational Sylvester criterion.
        assert all(fmpq_mat(k,k,[A[i,j]for i,j in product(range(k),repeat=2)]).det()>0 for k in range(1,28))
        b=fmpq_mat(27,1,[str(X[28*i+27])for i in range(27)])
        x=A.solve(b);v=Q(str((b.transpose()*x)[0,0]))
        remain=X[-1]-v
        return dict(first_derivatives_zero=True,raw_t_derivative_twice=str(X[-1]),
                    gauge_schur_correction=str(v),joint_reduced_second_derivative=str(remain),
                    Sylvester_positives=27,optimal_gauge_direction=list(map(str,x.entries())))
    out=dict(scalar_squared_energy=schur(H),lane_supporting_linear_functional=schur(F))
    assert out['scalar_squared_energy']['joint_reduced_second_derivative']=='256'
    data=json.dumps(out,indent=2)+'\n';Path('verify-D858-fixed-output-dps-stability.json').write_text(data)
    print(hashlib.sha256(data.encode()).hexdigest(),json.dumps(out,indent=2))
if __name__=='__main__':main()
