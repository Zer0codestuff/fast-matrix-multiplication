#!/usr/bin/env python3
"""Derive exact second-order necessary conditions in the 10 nongauge directions."""
from itertools import combinations_with_replacement
from math import lcm,gcd
from pathlib import Path
import numpy as np
from flint import nmod_mat
import hashlib,json
from verify_D873_DPS48_full_tangent import raw,mod,rec
from verify_D866_DPS48_packet_arc_quotient_depth import piv

def quadratics(T,Dirs):
    U,V,W=[T[:,i,:]for i in range(3)]
    def tens(u,v,w):return np.einsum('ti,tj,tk->ijk',u,v,w).reshape(-1)
    Q=[]
    for i,j in combinations_with_replacement(range(len(Dirs)),2):
        a,b,c=[Dirs[i,:,k,:]for k in range(3)]
        x,y,z=[Dirs[j,:,k,:]for k in range(3)]
        q=tens(a,y,W)+tens(a,V,z)+tens(U,b,z)
        if i!=j:q+=tens(x,b,W)+tens(x,V,c)+tens(U,y,c)
        Q.append(q)
    return np.array(Q).T

def main():
    T,_,J=raw()
    A=json.loads(Path('verify-D873-DPS48-full-tangent.json').read_text())
    pivs=set(A['gauge_pivot_coordinates']);free=[i for i in range(2304)if i not in pivs]
    B=np.zeros((10,2304),dtype=np.int64)
    for k,t in enumerate(A['tangent_basis']):
        for i,x in t:B[k,i]=x
    Q=quadratics(T,B.reshape(10,48,3,16))
    Jg=J[free].T.astype(np.int64)
    p0=1009
    ic=piv(Jg.tolist(),p0);ir=piv(Jg[:,ic].T.tolist(),p0)
    assert len(ic)==len(ir)==2153
    G=Jg[:,ic];M=G[ir,:]
    I0=mod(M%p0,p0).inv()
    Z=mod(Q%p0,p0)-mod(G%p0,p0)*I0*mod(Q[ir,:]%p0,p0)
    rr=Z.rank()
    print('quadratic obstruction rank mod1009',rr,flush=True)
    s=piv([[int(Z[i,j])for i in range(4096)]for j in range(55)],p0)
    assert len(s)==rr
    if not s:
        out=dict(status='zero_mod_only',modular_obstruction_rank=0)
    else:
        coeff=None;M0=1;sol={}
        for p in (65521,65519,65497,65479,65449,65447):
            try:Mp=mod(M%p,p).inv()
            except ZeroDivisionError:continue
            R=(mod(G[s]%p,p)*Mp)
            xs=np.array(list(map(int,R.entries())),dtype=np.int64).reshape(rr,2153)
            if coeff is None:coeff=xs
            else:
                z=pow(M0,-1,p)
                coeff=coeff+M0*((xs-coeff)*z%p)
            M0*=p
            for i in range(rr):
                if i in sol:continue
                xyz=[rec(int(x),M0)for x in coeff[i]]
                if None in xyz:continue
                d=lcm(*(x.denominator for x in xyz));v=np.array([int(x*d)for x in xyz],dtype=np.int64)
                if int(np.max(np.abs(v)))*int(np.max(np.abs(Jg)))*len(v)>2**60:raise ArithmeticError('integer width')
                if np.any(v@Jg[ir,:]-d*Jg[s[i],:]):continue
                z=d*Q[s[i],:]-v@Q[ir,:]
                d0=gcd(*z.tolist());assert d0
                zz=z//d0
                sol[i]=dict(row=s[i],denominator=d,coefficients=[[int(ir[j]),int(x)]for j,x in enumerate(v)if x],primitive_obstruction=zz.tolist())
            print('verified',p,len(sol),flush=True)
            if len(sol)==rr:break
        assert len(sol)==rr
        out=dict(status='exact_necessary_conditions',modular_obstruction_rank=rr,
                 tangent_monomials=list(combinations_with_replacement(range(10),2)),
                 constraints=[sol[i]for i in range(rr)])
        print('constraint terms',[sum(x!=0 for x in o['primitive_obstruction']) for o in out['constraints']],flush=True)
    d=json.dumps(out,indent=2)+'\n';Path('verify-D874-DPS48-full-quadratic-obstructions.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
