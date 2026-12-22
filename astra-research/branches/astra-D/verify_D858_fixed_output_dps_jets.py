#!/usr/bin/env python3
"""Compute verified rational jets, or an exact modular witness of obstruction."""
from fractions import Fraction as Q
from math import lcm,gcd
from pathlib import Path
import hashlib,json,numpy as np
from flint import nmod_mat
from verify_D858_fixed_output_dps_tangent import ints,rec
from verify_D823_DPS48_stochastic_rounding_variance import load

def main():
    info=json.loads(Path('verify-D858-fixed-output-dps-tangent.json').read_text())
    (U,du),(V,dv),(W,dw)=map(ints,zip(*load()))
    J=np.zeros((48,32,16,16,16),dtype=np.int16)
    for i in range(48):
        for j in range(16):
            J[i,j,j,:,:]=np.outer(V[i],W[i]);J[i,16+j,:,j,:]=np.outer(U[i],W[i])
    t=np.zeros(1536,dtype=np.int64)
    for i,x in info['tangent_nonzero_entries']:t[i]=x
    g=set(info['gauge_fix_pivots']);k=next(j for j in range(1536)if t[j])
    free=[j for j in range(1536)if j!=k and j not in g];assert len(free)==1472
    J=np.ascontiguousarray(J.reshape(1536,4096)[free,:].T.astype(np.int64))
    prime_basis=1009;rREF,r=nmod_mat(1472,4096,J.T.flatten().tolist(),prime_basis).rref();assert r==1472
    rowidx=[next(j for j in range(4096)if rREF[i,j])for i in range(1472)]
    del rREF
    ISq=J[rowidx,:];IS=ISq.flatten().tolist();invs={}
    # Real derivatives are U_n/du,V_n/dv because J uses these common integer scales.
    series=[(np.column_stack((U,V)),1),(t.reshape(48,32),1)]
    stats=[]
    for n in range(2,13):
        d=lcm(*(series[j][1]*series[n-j][1] for j in range(1,n)))
        B=np.zeros((4096,),dtype=np.int64)
        for q in range(1,n):
            x,xd=series[q];y,yd=series[n-q]
            c=d//(xd*yd)
            bound=int(np.max(np.abs(x)))*int(np.max(np.abs(y)))*int(np.max(np.abs(W)))*c*48*n
            if bound>=2**60:raise ValueError(('integer arithmetic overflow guard',bound))
            B-=c*np.einsum('ti,tj,tk->ijk',x[:,:16],y[:,16:],W).reshape(-1)
        if not np.any(B):
            series.append((np.zeros((48,32),dtype=np.int64),1))
            stats.append(dict(order=n,zero=True));continue
        X=None;mod=1
        for p in (1009,1013,1019,1021,1031,1033,1039,1049,1051):
            if p not in invs:
                try: invs[p]=nmod_mat(1472,1472,IS,p).inv()
                except ZeroDivisionError:continue
            if d%p==0:continue
            q=(B[rowidx]%p).tolist()
            Xp=[int(x)for x in (invs[p]*nmod_mat(1472,1,q,p)).entries()]
            vv=np.array(Xp,dtype=np.int64)
            residue=(J@vv-B)%p;bad=np.flatnonzero(residue)
            if len(bad):
                b0=int(bad[0])
                # Incompatible over the rationals because the selected minor
                # is a unit mod p. Retain the explicit sparse left multiplier.
                z=nmod_mat(1,1472,J[b0].tolist(),p)*invs[p]
                coeff=[(int(j),int(v))for j,v in zip(rowidx,z.entries())if v]
                out=dict(status='obstruction',obstruction_order=n,prime=p,
                         forcing_integer_denominator=d,witness_equation=b0,residual=int(residue[b0]),
                         lhs_weighted_rows=coeff,orders=stats,tangent_location=k)
                break
            if X is None:X=Xp
            else:
                mi=pow(mod,-1,p)
                X=[x+mod*((y-x)*mi%p) for x,y in zip(X,Xp)]
            mod*=p
            t0=[rec(x,mod)for x in X]
            if None in t0:continue
            l=lcm(*(z.denominator for z in t0))
            wq=np.array([int(l*x)for x in t0],dtype=np.int64)
            if np.count_nonzero(J@wq-l*B):continue
            w=np.zeros(1536,dtype=np.int64);w[free]=wq
            den=l*d;g0=gcd(den,*w.tolist());w//=g0;den//=g0
            stats.append(dict(order=n,nnz=int(np.count_nonzero(w)),common_denominator=den,
                         max_abs_numerator=int(np.max(np.abs(w))),CRT_modulus=mod))
            series.append((w.reshape(48,32),den))
            print(n,stats[-1],flush=True);break
        else:
            out=dict(status='rational_reconstruction_needed',orders=stats,next_order=n,tangent_location=k);break
        if 'out' in locals():break
    else:out=dict(status='lifts_through_12_not_proof_of_arc',orders=stats,tangent_location=k)
    out['jet_coefficients']=[dict(order=n,den=den,entries=[[int(i),int(x)]for i,x in enumerate(z.reshape(-1))if x])for n,(z,den)in enumerate(series)if n>0]
    data=json.dumps(out,indent=2)+'\n';Path('verify-D858-fixed-output-dps-jets.json').write_text(data)
    print(hashlib.sha256(data.encode()).hexdigest(),out['status'],flush=True)
if __name__=='__main__':main()
