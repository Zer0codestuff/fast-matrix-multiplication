"""Reconstruct fixed-B and fixed-A two-parameter exact rational charts."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from flint import fmpq,fmpq_poly,nmod_mat,fmpq_mpoly_ctx
from scout_DPS48_F37_curve_arithmetic import ref
from audit_DPS48_surface_pair_minors import ctx,mono,S,T,fmod,jpoly
import construct_DPS48_BA_two_pencil_surface as core
from reconstruct_DPS48_full_tangent import frac
from scout_DPS48_four_and_five_params import target
import json,time,sys
ZERO=ctx.constant(0)
def reconstruct(x,y,D):
    p,q=65521,65497;m=p*q;z=x+p*((y-x)*pow(p,-1,q)%q)
    z*=D;z%=m
    return fmpq(z if z<m//2 else z-m,D)
def main():
    H=[json.loads(Path(f'DPS48-FIXED-LEG-TWO-PADE-p{p}-d12.json').read_bytes())for p in (65521,65497)]
    O=[];tm=time.monotonic()
    for I,J in zip(*H,strict=True):
        f=I['fixed_leg'];assert f==J['fixed_leg'];g=1-f
        a,b=[R['fits']['C']for R in (I,J)];assert a['caps']==b['caps']
        Q=[{(i,j):z for i,j,z in U['denominator']}for U in (a,b)]
        N=ctx.from_dict({ij:reconstruct(Q[0].get(ij,0),Q[1].get(ij,0),1)for ij in (set(Q[0])|set(Q[1]))})
        X=[{(i,j):z for i,j,z in U['numerator_support']}for U in (a,b)]
        Z0=[0]*768;M=set(X[0])|set(X[1])
        C=[ctx.from_dict({ij:reconstruct(X[0].get(ij,Z0)[k],X[1].get(ij,Z0)[k],2)for ij in M})for k in range(768)]
        assert all(C[16*r+i](0,0)==fmpq(F(w).numerator,F(w).denominator)for r,R in enumerate(ref[2])for i,w in enumerate(R))
        C=[C[16*r:16*(r+1)]for r in range(48)]
        # Divide common projective factors per column; general mixed charts
        # can then be transported without carrying their term denominators.
        Y=[];dropped=[]
        for r,R in enumerate(C):
            g0=None
            for z in R:
                if z:g0=z if g0 is None else g0.gcd(z)
            Y.append([z//g0 if z else z for z in R]);dropped.append(g0)
        A=[[ctx.constant(fmpq(x.numerator,x.denominator))for x in R]for R in ref[f]]
        X0=[[u[i]*v[j]for u,v in zip(A,Y,strict=True)]for i,j in product(range(16),repeat=2)]
        Y0=target(f,2,g)
        p=65521;M0=nmod_mat([[fmod(f0(0,0),p)for f0 in R]for R in X0],p).transpose()
        R,r=M0.rref();assert r==48
        ids=[next(j for j in range(256)if R[i,j])for i in range(48)]
        O0=core.solve(X0,Y0,ids);assert O0 is not None
        D,Z=O0
        C=Y
        # Restore canonical term gauge at the origin while preserving formulas.
        for r in range(48):
            i=next(i for i,v in enumerate(ref[2][r])if v)
            v=ref[2][r][i];c=fmpq(v.numerator,v.denominator)/C[r][i](0,0)
            C[r]=[f*c for f in C[r]];Z[r]=[f/c for f in Z[r]]
        assert any(C)
        E=dict(fixed_leg=f,moving_leg=g,C=[[jpoly(f)for f in R]for R in C],moving_numerator=[[jpoly(f)for f in R]for R in Z],moving_denominator=jpoly(D),C_original_denominator=jpoly(N),verified_coeff_identities=4096,selected_rows=ids)
        O.append(E);Path('DPS48-FIXED-LEG-TWO-PARAM-EXACT.json').write_text(json.dumps(O,indent=2)+'\n')
        print('exact',f,'C denominator',str(N),'moving denominator',str(D.factor()),time.monotonic()-tm,flush=True)
if __name__=='__main__':main()
