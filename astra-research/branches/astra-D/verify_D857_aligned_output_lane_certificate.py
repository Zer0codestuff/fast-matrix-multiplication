#!/usr/bin/env python3
"""D857 replay: classwise DPS moments and an exact rectangular positive control."""
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
import hashlib,json,numpy as np
from verify_D847_dps_entangling_minimax import reshape,norm,mul,transpose,rank
from verify_D823_DPS48_stochastic_rounding_variance import load
from verify_D856_general_rectangular_vector_lift import exact_bank,sq

def dps():
    T=[tuple(map(reshape,t)) for t in load()]
    out=[]
    for rr in (1,2):
        X=[t for t in T if rank(t[2])==rr]
        assert len(X)==(32 if rr==1 else 16)
        ampl={norm(u)*norm(v)*norm(w)for u,v,w in X};assert ampl=={8*rr}
        for axis in range(3):
            B,C=[[[Q(0)]*4 for _ in range(4)]for _ in range(2)]
            for t in X:
                u,v=t[axis],t[(axis-1)%3]
                a=mul(u,transpose(u));b=mul(transpose(v),v)
                for i,j in product(range(4),repeat=2):
                    B[i][j]+=a[i][j]/norm(u);C[i][j]+=b[i][j]/norm(v)
            assert all(B[i][j]==C[i][j]==Q(len(X),4)*(i==j) for i,j in product(range(4),repeat=2))
        out.append(dict(out_factor_rank=rr,member_count=len(X),amplitude_squared=str(next(iter(ampl))),
                        each_incoming_and_outgoing_moment_multiplier=len(X)//4))
    return out

def ck(T):
    for i,k,l,j,t,r in product(range(2),range(3),range(3),range(2),range(2),range(2)):
        assert sum(u[i,k]*v[l,j]*w[t,r] for u,v,w in T)==int(k==l and i==r and j==t)
    a=sum(sq(u)*sq(v)*sq(w)for u,v,w in T)
    b=sum(sq(u@v)*sq(w)for u,v,w in T)
    return dict(Phi=str(a),Psi=str(b))

def rectangle():
    T=exact_bank();T2=T.copy();B=T.copy()
    delta=Q(0)
    for i,j in ((5,10),(6,7)):
        u,v,w=T[i];a,b,c=T[j];assert np.array_equal(w,c)
        assert np.sum(u*a)==np.sum(v*b)==0
        assert sq(u)==sq(v)==2 and sq(a)==sq(b)==1 and sq(w)==1
        T2[i],T2[j]=T2[j],T2[i]
        # Fixed-W scalar rebase to match the *lane* benchmark with no novelty over this stronger control.
        B[i]=(u+a,Q(1,2)*(v+b),w);B[j]=(u-a,Q(1,2)*(v-b),w)
        delta+=2*Q(3,2)**2-(4+1)
    o0=ck(T);o2=ck(T2);ob=ck(B)
    assert o0==o2==dict(Phi='36',Psi='24')
    assert ob['Phi']=='35' and delta==-1
    return dict(count=11,Brent_coefficients_each=144,original=o0,swapped_layout=o2,
                balanced_lanes_Phi='35',rational_scalar_rebase=ob,strict_relative_to_two_selected_tapes_only=True)

def main():
    out=dict(dps_class_moments=dps(),rectangular_non_global_control=rectangle())
    data=json.dumps(out,indent=2)+'\n';Path('verify-D857-aligned-output-lane-certificate.json').write_text(data)
    print(hashlib.sha256(data.encode()).hexdigest(),json.dumps(out,indent=2))
if __name__=='__main__':main()
