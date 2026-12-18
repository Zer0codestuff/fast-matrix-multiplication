#!/usr/bin/env python3
"""A checkable nonnegative weighted-slice LP lower bound for residual binary rank."""
from pathlib import Path
import numpy as np
from fractions import Fraction
from math import lcm
import itertools,json,sys
D=Path(__file__).resolve().parent
from residual_structure import slices,choose_comb,rank

def simplex(A,c):
    m,n=A.shape
    T=np.zeros((m+1,n+m+1))
    T[:m,:n]=A;T[:m,n:n+m]=np.eye(m);T[:m,-1]=1+1e-4*np.random.default_rng(20261218).random(m);T[-1,:n]=-c
    ids=np.arange(n,n+m);eps=1e-10
    for k in range(12000):
        j=int(np.argmin(T[-1,:-1]))
        if T[-1,j]>=-eps:break
        allow=np.flatnonzero(T[:-1,j]>eps)
        rates=T[allow,-1]/T[allow,j]
        rmin=np.min(rates)
        swap=allow[np.flatnonzero(rates<=rmin+eps)]
        i=int(min(swap,key=lambda x:ids[x]))
        T[i]/=T[i,j];c0=T[:,j].copy();c0[i]=0;T-=c0[:,None]*T[i]
        ids[i]=j
    else:raise RuntimeError('simplex iteration limit')
    z=np.zeros(n+m)
    for i,j in enumerate(ids):z[j]=T[i,-1]
    return z[:n],T[-1,-1],k
if __name__=='__main__':
    data=[]
    for n in sys.argv[1:] or ['4x4x4_48_201','4x4x4_48_canonical']:
        D0=json.loads((D/(n+'_residual_8cube.json')).read_text());T=D0['residual']
        for axis in range(3):
            S=slices(T,axis);rk=[rank(choose_comb(S,x)) for x in range(1,256)]
            full=[i+1 for i,r in enumerate(rk) if r==8];assert len(full)==72
            weights=[sum((x&v).bit_count()%2 for x in full) for v in range(1,256)]
            exceptional=[v for v in range(1,256) if weights[v-1]>40];assert len(exceptional)==6 and all(weights[v-1]==48 for v in exceptional)
            f=next(x for x in full if all(not (x&v).bit_count()%2 for v in exceptional))
            # Use weight1 on all invertible slices, plus weight8 at f.
            direct=[int(i+1 in full)+8*int(i+1==f) for i in range(255)]
            A=np.array([[(v&x).bit_count()%2 for x in range(1,256)] for v in range(1,256)],dtype=np.float64)
            stats=(np.array(direct)@np.array(rk),max(A@np.array(direct)))
            assert stats==(640,48)
            z,opt,it=simplex(A,np.array(rk))
            q=[Fraction(float(x)).limit_denominator(10000) if x>1e-9 else Fraction(0) for x in z]
            d=1000000;u=[int(round(float(x)*d)) for x in q]
            lhs=[sum(u[x-1] for x in range(1,256) if (x&v).bit_count()%2) for v in range(1,256)]
            cert=max(lhs)
            g=sum(a*b for a,b in zip(u,rk))
            assert cert and u and g
            result={'scheme':n,'axis':axis,'simplex_iter':it,'estimate':float(opt),
                    'weighted_rank_sum':g,'max_factor_coverage':cert,'exact_ratio':str(Fraction(g,cert)),
                    'binary_rank_lower':(g+cert-1)//cert,'certificate_nonzero_weights':[(i+1,v) for i,v in enumerate(u) if v],
                    'direct_invertible_certificate':{'full_rank_slice_masks':full,'exceptional_factor_masks':exceptional,'annihilating_full_rank_slice':f,'weighted_ratio':'40/3'}}
            data.append(result)
            print({k:v for k,v in result.items() if not isinstance(v,(list,dict))},flush=True)
    (D/'residual_slice_coverage_lp_certificates.json').write_text(json.dumps(data,indent=2)+'\n')
