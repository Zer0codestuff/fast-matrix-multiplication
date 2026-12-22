#!/usr/bin/env python3
"""All 55 exact homogeneous order-two lifts; scout cubic normal obstructions."""
from itertools import combinations_with_replacement,product
from math import lcm
from pathlib import Path
import numpy as np
import hashlib,json
from verify_D873_DPS48_full_tangent import raw,mod,rec
from verify_D874_DPS48_full_quadratic_obstructions import quadratics
from verify_D866_DPS48_packet_arc_quotient_depth import piv

def main():
    T,_,J=raw()
    A=json.loads(Path('verify-D873-DPS48-full-tangent.json').read_text())
    pivs=set(A['gauge_pivot_coordinates']);free=[i for i in range(2304)if i not in pivs]
    B=np.zeros((10,2304),dtype=np.int64)
    for k,t in enumerate(A['tangent_basis']):
        for i,x in t:B[k,i]=x
    B1=B.reshape(10,48,3,16)
    Q=-quadratics(T,B1)
    Jg=J[free].T.astype(np.int64)
    p0=1009;ic=piv(Jg.tolist(),p0);ir=piv(Jg[:,ic].T.tolist(),p0)
    assert len(ic)==len(ir)==2153
    G=Jg[:,ic];M=G[ir,:]
    I0=mod(M%p0,p0).inv()
    Z=mod(Q%p0,p0)-mod(G%p0,p0)*I0*mod(Q[ir,:]%p0,p0)
    assert Z.rank()==0
    tx=None;M0=1;sol={}
    for p in (65521,65519,65497,65479,65449,65447):
        try:Mp=mod(M%p,p).inv()
        except ZeroDivisionError:continue
        X=Mp*mod(Q[ir,:]%p,p)
        xs=np.array(list(map(int,X.entries())),dtype=np.int64).reshape(2153,55).T
        if tx is None:tx=xs
        else:
            c=pow(M0,-1,p)
            tx=tx+M0*((xs-tx)*c%p)
        M0*=p
        for i in range(55):
            if i in sol:continue
            R=[rec(int(z),M0)for z in tx[i]]
            if None in R:continue
            d=lcm(*(x.denominator for x in R));v=np.array([int(x*d)for x in R],dtype=np.int64)
            if int(np.max(np.abs(v)))*int(np.max(np.abs(G)))*len(v)>2**60:raise ArithmeticError('integer width')
            if np.any(G@v-d*Q[:,i]):continue
            sol[i]=(v,d)
        print('exact lifts',p,len(sol),flush=True)
        if len(sol)==55:break
    assert len(sol)==55
    d=lcm(*(e for v,e in sol.values()))
    cidx=[free[j]for j in ic];B2=np.zeros((55,2304),dtype=np.int64)
    for i,(v,e) in sol.items():B2[i,cidx]=v*(d//e)
    print('second-order common denom',d,'largest integral coefficient',int(np.max(np.abs(B2))),flush=True)
    stats=dict(exact_second_order_monomials=list(combinations_with_replacement(range(10),2)),
               chart_free_tensor_coordinates=[free[i]for i in range(len(free))if i not in set(ic)],
               second_order_common_denominator=d,
               second_order_coeffs=[[[int(i),int(v)]for i,v in enumerate(r)if v]for r in B2])
    s=json.dumps(stats,indent=2)+'\n';Path('verify-D875-DPS48-full-exact-second-order.json').write_text(s)
    print('second-order exact sha',hashlib.sha256(s.encode()).hexdigest(),flush=True)
    # Cubic forcing, initially only a modular scout; all input jets already exact.
    m2=stats['exact_second_order_monomials'];m3=list(combinations_with_replacement(range(10),3));pos={q:i for i,q in enumerate(m3)}
    Q3=np.zeros((220,4096),dtype=np.int64)
    B2=B2.reshape(55,48,3,16)%p0
    def tens(u,v,w):return np.einsum('ti,tj,tk->ijk',u,v,w).reshape(-1)
    U,V,W=[T[:,i,:] for i in range(3)]
    for i,k in product(range(10),range(55)):
        a,b,c=[B1[i,:,h,:]for h in range(3)]
        x,y,z=[B2[k,:,h,:]for h in range(3)]
        j=pos[tuple(sorted((i,)+m2[k]))]
        Q3[j]+=tens(a,y,W)+tens(x,b,W)+tens(a,V,z)+tens(x,V,c)+tens(U,b,z)+tens(U,y,c)
    for i,j,k in product(range(10),repeat=3):
        ii=pos[tuple(sorted((i,j,k)))]
        Q3[ii]+=(d%p0)*tens(B1[i,:,0,:],B1[j,:,1,:],B1[k,:,2,:])
    Q3=Q3.T%p0
    E=mod(Q3,p0)-mod(G%p0,p0)*I0*mod(Q3[ir,:],p0)
    rr=E.rank()
    print('cubic obstruction rank mod',p0,rr,flush=True)
    parents=[[int(E[i,j])for j in range(220)]for i in range(4096)]
    ri=piv(list(map(list,zip(*parents))),p0)
    output=dict(prime=p0,cubic_rank_mod=rr,cubic_monomials=m3,obstruction_basis_rows=ri,obstruction_basis=[parents[i]for i in ri])
    s=json.dumps(output,indent=2)+'\n';Path('scout-D875-DPS48-full-cubic-obstructions.json').write_text(s)
    print('cubic sha',hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
