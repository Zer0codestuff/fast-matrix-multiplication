#!/usr/bin/env python3
"""Replay local rank-one and CP-fiber rigidity within the D866 UV space."""
from pathlib import Path
import numpy as np
from flint import nmod_mat,fmpz_poly
import hashlib,json
from verify_D858_fixed_output_dps_tangent import ints
from verify_D858_fixed_output_dps_arc import det
from verify_D866_DPS48_packet_arc_quotient_depth import piv
from verify_D823_DPS48_stochastic_rounding_variance import load

def main():
    j=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_text())['jet_coefficients']
    K=json.loads(Path('verify-D862-DPS48-exact-24-slot-arc.json').read_text())['moving_labels']
    Z=np.zeros((3,48,32),dtype=np.int64)
    for k in range(2):
        for i,x in j[k]['entries']:Z[k+1].reshape(-1)[i]=x
    (U,du),(V,dv),(W,dw)=map(ints,zip(*load()))
    Z[0]=np.column_stack((U,V));Z[2]+=Z[1];Z[1]+=Z[0]
    p=1009;t=fmpz_poly([0,1]);d=2*(t+1);zero=fmpz_poly()
    G=[[d,t,t,zero],[zero,d-t,-t,zero],[zero,-t,d-t,zero],[zero,t,t,d]]
    adj=[[(-1)**(a+b)*det([[G[i][j]for j in range(4)if j!=a]for i in range(4)if i!=b])for b in range(4)]for a in range(4)]
    def re(x):return [list(x[i:i+4])for i in range(0,16,4)]
    def mm(A,B):return [sum(a*b for a,b in zip(x,y))for x in A for y in zip(*B)]
    def nmod(Z):return nmod_mat(*Z.shape,Z.reshape(-1).tolist(),p)
    P=[[fmpz_poly(Z[:,i,x].tolist())for x in range(32)]for i in K]
    A=[mm(re(z[:16]),G)for z in P];B=[mm(adj,re(z[16:]))for z in P]
    T=[[x*y for x in a for y in b]for a,b in zip(A,B)]
    row=[np.outer(U[i],V[i]).reshape(-1).tolist()for i in K]
    dr=[]
    for v in T:
        dr.append([int(z[1]) for z in v])
        row.extend([int(z[k])for z in v]for k in range(1,max(z.degree()for z in v)+1))
    is0=piv(list(map(list,zip(*row))),p)
    assert is0[:24]==list(range(24)) and len(is0)==36
    M=np.array([row[k]for k in is0],dtype=np.int64)%p
    Q=M.reshape(36,16,16);qs=piv(M.tolist(),p)
    X=nmod(np.array(dr,dtype=np.int64)[:,qs]%p)*nmod(M[:,qs]).inv()
    kk=np.array([[int(X[i,j]) for j in range(24,36)]for i in range(24)])
    JW=np.einsum('ti,tj->tij',kk,W[K]).reshape(24,-1)%p
    assert np.count_nonzero(JW.sum(axis=0)%p)==0
    jrank=nmod(JW).rank();assert jrank==23
    tangent=[]
    for i,slot in enumerate(K):
        u=U[slot];v=V[slot];a=int(np.flatnonzero(u)[0]);b=int(np.flatnonzero(v)[0])
        E=Q*u[a]*v[b]-Q[:,:,b:b+1]*v[None,None,:]*u[a]-Q[:,a:a+1,:]*u[None,:,None]*v[b]+Q[:,a,b,None,None]*np.outer(u,v)
        rr=nmod(E.reshape(36,-1)%p).rank()
        assert rr==34 and np.any(kk[i])
        tangent.append(dict(slot=slot,jacobian_rank_mod_p=rr,nonzero_quotient_tangent=True))
    out=dict(ambient_uv_basis_coefficient_rows=is0,selected_coordinates=qs,
             prime=p,rank_one_jacobians=tangent,coupled_CP_quotient_jacobian_rank_mod_p=jrank)
    d=json.dumps(out,indent=2)+'\n';Path('verify-D867-DPS48-wide-space-local-arc.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),len(tangent),jrank,flush=True)
if __name__=='__main__':main()
