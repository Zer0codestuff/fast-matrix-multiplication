#!/usr/bin/env python3
"""Exact gauge-invariant diagnostics for both poles of the D858 arc."""
from pathlib import Path
from itertools import product
import json,hashlib
import numpy as np
from flint import fmpz_poly
from verify_D858_fixed_output_dps_tangent import ints
from verify_D823_DPS48_stochastic_rounding_variance import load

def main():
    j=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_text())['jet_coefficients']
    Z=np.zeros((3,48,32),dtype=np.int64)
    for k in range(2):
        for i,x in j[k]['entries']:Z[k+1].reshape(-1)[i]=x
    (U,du),(V,dv),(W,dw)=map(ints,zip(*load()))
    Z[0]=np.column_stack((U,V));Z[2]+=Z[1];Z[1]+=Z[0]
    A=Z[:,:,:16].reshape(3,48,4,4); B=Z[:,:,16:].reshape(3,48,4,4)
    W=W.reshape(48,4,4);Q=np.zeros((5,48,4,4),dtype=np.int64)
    for e,f in product(range(3),repeat=2):Q[e+f]+=A[e]@B[f]
    for e,c in enumerate([1,2,1,0,0]):assert np.array_equal(Q[e],c*Q[0])
    den=du*dv*dw
    fact=[[(0,12,12),(12,28,0),(28,0,28)],[(0,31,12),(12,0,0),(31,12,31)]]
    x=fmpz_poly([1,1]);res=[]
    for i,group in enumerate(fact):
        I,J,K=[sorted(t[m]for t in group)for m in range(3)];assert I==J==K and len(set(I))==3
        allc=[];z=fmpz_poly([1])
        for a,b,c in group:
            y=np.zeros(5,dtype=np.int64)
            for e,f in product(range(3),repeat=2):y[e+f]+=int(np.trace(A[e,a]@B[f,b]@W[c]))
            allc.append(y.tolist());z*=fmpz_poly(y.tolist())
        assert z==den**3*x**(5 if i==0 else 7)
        res.append(dict(zero_based_trace_triples=group,integer_numerator_factors=allc,
                        reduced_invariant='1/(t+1)'if i==0 else 't+1',
                        pole='t=-1'if i==0 else 't=infinity'))
    out=dict(uv_products_separately_constant=True,uv_coefficient_checks=5*48*16,
             slot_scalings_cancel_by_exact_multidegree=True,invariants=res)
    data=json.dumps(out,indent=2)+'\n';Path('verify-D859-fixed-output-dps-poles.json').write_text(data)
    print(hashlib.sha256(data.encode()).hexdigest(),json.dumps(out,indent=2))
if __name__=='__main__':main()
