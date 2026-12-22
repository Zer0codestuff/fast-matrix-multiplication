#!/usr/bin/env python3
"""Guess common bivariate rational charts from exact jets; then prove all Brent coefficients."""
from pathlib import Path
from fractions import Fraction as Q
from math import lcm,gcd
from itertools import product
import json,hashlib
import numpy as np
from flint import fmpq_mat
from verify_D878_DPS48_other_fixed_leg_tangents import matrices
from verify_D873_DPS48_full_tangent import raw,mod
from verify_D866_DPS48_packet_arc_quotient_depth import piv

def mons(d):return [(i,k-i)for k in range(d+1)for i in range(k+1)]
def fit(S,d,e,max_order):
    A=mons(d);rows=[]
    for a,b in mons(max_order):
        if a+b<=e:continue
        ks=[(a-x,b-y)for x,y in A];D=lcm(*(S[z][1]for z in ks if z in S))
        E=np.column_stack([S[z][0].reshape(-1)*(D//S[z][1]) if z in S else np.zeros(1536,np.int64) for z in ks])
        rows.extend(z.tolist()for z in E if any(z))
    R=np.array(rows,dtype=np.int64)
    if not len(R):return [Q(1)]+[Q(0)]*(len(A)-1)
    # Solve affine denominator normalization q(0,0)=1.
    C=np.column_stack((R[:,1:],-R[:,0]))
    ir=piv((C%1009).T.tolist(),1009)
    B,n=fmpq_mat(len(ir),len(A),C[ir].reshape(-1).tolist()).rref()
    i0=[]
    for i in range(n):i0.append(next(j for j in range(len(A))if B[i,j]))
    if len(A)-1 in i0:return None
    h=[Q(0)]*len(A);h[0]=Q(1)
    for i,j in enumerate(i0):h[j+1]=Q(str(B[i,len(A)-1]))
    d0=lcm(*(z.denominator for z in h));z=np.array([int(x*d0)for x in h],np.int64)
    if int(np.max(np.abs(R)))*int(np.max(np.abs(z)))*len(z)>=2**59:
        if np.any(R.astype(object)@z.astype(object)):return None
    elif np.any(R@z):return None
    return h

def proof(S,h,d,e,W):
    A=mons(d);M={z:c for z,c in zip(A,h)if c}
    F={}
    for a,b in mons(e):
        terms=[(z,S[(a-z[0],b-z[1])])for z in M if (a-z[0],b-z[1]) in S]
        dn=lcm(*(r*M[z].denominator for z,(u,r) in terms))
        Z=np.zeros((48,32),dtype=np.int64)
        for z,(u,r) in terms:
            Z+=int(dn*M[z]/r)*u
        F[a,b]=(Z,dn)
    den=lcm(*(c.denominator for c in M.values()),*(dd for u,dd in F.values()))
    QF={z:u*(den//dd)for z,(u,dd)in F.items() if np.any(u)}
    NM={z:int(c*den)for z,c in M.items()}
    T0=np.einsum('ti,tj,tk->ijk',S[0,0][0][:,:16],S[0,0][0][:,16:],W)
    G={}
    for (a,b),U in QF.items():
        for (c,d),V in QF.items():
            z=(a+c,b+d)
            G[z]=G.get(z,0)+np.einsum('ti,tj,tk->ijk',U[:,:16],V[:,16:],W)
    for (a,b),U in NM.items():
        for (c,d),V in NM.items():
            z=(a+c,b+d)
            G[z]=G.get(z,0)-U*V*T0
    if any(np.any(v)for v in G.values()):return None
    return dict(denominator=[[list(z),c]for z,c in NM.items()],
                numerator=[[list(z),[[int(i),int(v)]for i,v in enumerate(x.reshape(-1))if v]]for z,x in QF.items()],
                verified_Brent_monomial_layers=len(G),verified_scalar_coefficients=4096*len(G))

def main():
    T,ds,_=raw()
    for axis in (0,1):
        key='UVW'[axis];j=json.loads(Path('verify-D879-DPS48-fixed-'+key+'-jets.json').read_text())
        order,(U,V,W),_,_=matrices(T,axis)
        S={(0,0):(np.column_stack((U,V)),1)}
        for e,d,b in j['jet']:
            z=np.zeros(1536,np.int64)
            for i,v in b:z[i]=v
            S[tuple(e)]=(z.reshape(48,32),d)
        done=False
        for d,e in [(0,2),(1,1),(1,2),(2,2),(2,3),(3,2),(3,3),(3,4),(4,4),(4,5),(5,5),(5,6)]:
            if max(d,e)>=j['degree']:continue
            h=fit(S,d,e,j['degree'])
            if h is None:continue
            print(key,'candidate',d,e,h,flush=True)
            out=proof(S,h,d,e,W)
            if out is None:continue
            out.update(status='exact_bivariate',axis_fixed=key,working_order=order,fit_jet_order=j['degree'],
                       denominator_bound=d,numerator_bound=e)
            xs=json.dumps(out,indent=2)+'\n';Path('verify-D881-DPS48-fixed-'+key+'-rational-surface.json').write_text(xs)
            print(hashlib.sha256(xs.encode()).hexdigest(),key,'exact!',out['verified_scalar_coefficients'],flush=True)
            done=True;break
        if not done: print(key,'no exact common denominator in tested degrees',flush=True)
if __name__=='__main__':main()
