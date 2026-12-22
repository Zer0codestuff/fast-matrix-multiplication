#!/usr/bin/env python3
"""Global all-24 classification in the enlarged UV space of the 24-packet."""
import json,hashlib
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
from flint import fmpq_mat
from sympy import symbols,Rational,cancel
from verify_D869_DPS48_wide_space_label_loci import data_exact
from verify_D858_fixed_output_dps_tangent import ints
from verify_D823_DPS48_stochastic_rounding_variance import load
from verify_D866_DPS48_packet_arc_quotient_depth import piv

def main():
    K,base,F,_,gates,s,_=data_exact();(_, _),(_, _),(W,dw)=map(ints,zip(*load()))
    meta=json.loads(Path('verify-D869-DPS48-wide-space-label-loci.json').read_text())
    assert K==[d['slot']for d in meta]
    H=np.array([np.outer(r,W[i]).reshape(-1).tolist()for i,f in zip(K,F)for r in f],dtype=np.int64).T
    assert H.shape==(4096,52)
    cols=piv(H.tolist(),1009);rows=piv(H[:,cols].T.tolist(),1009)
    free=[j for j in range(52)if j not in set(cols)]
    assert len(cols)==47 and free==[34,41,44,47,51]
    B=fmpq_mat(47,47,H[rows,:][:,cols].flatten().tolist()).solve(fmpq_mat(47,5,(-H[rows,:][:,free]).flatten().tolist()))
    A=np.zeros((52,5),dtype=object)
    A[cols,:]=np.array([Q(str(x))for x in B.entries()],dtype=object).reshape(47,5)
    A[free,:]=np.eye(5,dtype=np.int64)
    assert not np.any(H.astype(object)@A)
    starts=[sum(len(c)for c in F[:i])for i in range(24)]
    c0=np.zeros(52,dtype=object)
    for i,k in enumerate(starts):c0[k]=1/Q(meta[i]['gate_values_on_polynomial_coefficients'][0])
    original=np.einsum('kt,km->tm',np.array(base,dtype=np.int64),W[K]).reshape(-1)
    assert np.array_equal(H.astype(object)@c0,original)
    t,x0,x1,x2,x3,x4=symbols('t x0 x1 x2 x3 x4')
    X=[x0,x1,x2,x3,x4]
    co=[Rational(c0[i])+sum(Rational(v)*x for v,x in zip(A[i],X))for i in range(52)]
    cons=[]
    for i,k in enumerate(starts):
        g=[Rational(a)for a in meta[i]['gate_values_on_polynomial_coefficients']]
        assert cancel(sum(a*z for a,z in zip(g,co[k:k+len(g)])))==1
        if len(g)==3:
            j=len(cons)
            assert all(cancel(x-y)==0 for x,y in zip(co[k:k+3],[2-2*x4,2*x4,X[j]]))
            cons.append(dict(slot=K[i],coefficient_indexes=[k,k+1,k+2],
                                  zero_polynomial=f'x{j}*(1-x4)-2*x4^2'))
    assert len(cons)==4
    u=t/(t+1);subs={x:(u if i==4 else 2*u*u/(1-u))for i,x in enumerate(X)}
    for i,k in enumerate(starts):
        g=sum(Rational(a)*t**j for j,a in enumerate(meta[i]['gate_values_on_polynomial_coefficients']))
        for ell in range(len(F[i])):
            assert cancel(co[k+ell].subs(subs)-t**ell/g)==0
    out=dict(packet_labels=K,equation_shape=list(H.shape),rank=47,affine_nullity=5,
             independent_columns=cols,independent_rows=rows,free_coefficients=free,
             basis_kernel=[list(map(str,v))for v in A],
             base_coefficients=list(map(str,c0)),conics=cons,
             symbolic_parameter_checks=52,global_parameter='x4=t/(1+t), x4!=1; all xj=2*x4^2/(1-x4)')
    s=json.dumps(out,indent=2)+'\n';Path('verify-D870-DPS48-wide-space-global-arc.json').write_text(s)
    print(hashlib.sha256(s.encode()).hexdigest(),len(cons),out['rank'],out['free_coefficients'],flush=True)
if __name__=='__main__':main()
