#!/usr/bin/env python3
"""Full unconstrained Brent tangent of the 24 moving slots."""
from pathlib import Path
import numpy as np
from flint import nmod_mat
import hashlib,json
from verify_D858_fixed_output_dps_tangent import ints
from verify_D823_DPS48_stochastic_rounding_variance import load

def main():
    K=json.loads(Path('verify-D862-DPS48-exact-24-slot-arc.json').read_text())['moving_labels']
    (U,du),(V,dv),(W,dw)=map(ints,zip(*load()))
    U=U[K];V=V[K];W=W[K]
    J=np.zeros((24,48,16,16,16),dtype=np.int16)
    for k in range(24):
        for j in range(16):
            J[k,j,j,:,:]=np.outer(V[k],W[k]);J[k,16+j,:,j,:]=np.outer(U[k],W[k]);J[k,32+j,:,:,j]=np.outer(U[k],V[k])
    J=J.reshape(1152,4096)
    r0=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_text())['jet_coefficients'][0]
    z=np.zeros((48,32),dtype=np.int64)
    for i,x in r0['entries']:z.reshape(-1)[i]=x
    D=np.array([[0,1,1,0],[0,-1,-1,0],[0,-1,-1,0],[0,1,1,0]],dtype=np.int64) # 2G'(0)
    A=2*z[K,:16]+(U.reshape(24,4,4)@D).reshape(24,16)
    B=2*z[K,16:]-(D@V.reshape(24,4,4)).reshape(24,16)
    delta=np.column_stack((A,B,np.zeros((24,16),dtype=np.int64)))
    assert not np.count_nonzero(delta.reshape(-1)@J)
    forbidden=[];gl=[]
    for i in range(24):
        a,b=[int(np.flatnonzero(z[i])[0])for z in (U,V)]
        forbidden += [48*i+a,48*i+16+b]
        Q=np.zeros((24,48),dtype=np.int64);Q[i,:16]=U[i];Q[i,32:]=-W[i];gl.append(Q.reshape(-1))
        Q=np.zeros((24,48),dtype=np.int64);Q[i,16:32]=V[i];Q[i,32:]=-W[i];gl.append(Q.reshape(-1))
    G=np.stack(gl);assert not np.count_nonzero(G@J)
    mod=1009
    B0=G[:,forbidden]
    assert nmod_mat(48,48,B0.reshape(-1).tolist(),mod).rank()==48
    free=[j for j in range(1152)if j not in set(forbidden)]
    # At least 1103 exact independent equations varying the ungauged entries.
    m0= nmod_mat(1104,4096,J[free].flatten().tolist(),mod)
    assert m0.rank()==1103
    # Short witness of non-gauge tangent (mod 1009 suffices once exact null).
    r=nmod_mat(49,1152,np.vstack((G,delta.reshape(-1))).flatten().tolist(),mod).rank()
    assert r==49
    out=dict(packet_labels=K,prime=mod,unknowns=1152,Brent_coefficients=4096,
             exact_gauge_zero_DBrent=True,gauge_rank=48,fixed_gauge_coords=forbidden,
             restricted_Jacobian_rank=1103,exact_nongauge_arc_derivative_checked=True,
             tangent_modulo_gauge_dimension=1)
    d=json.dumps(out,indent=2)+'\n';Path('verify-D872-DPS48-packet-unrestricted-local.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),r,flush=True)
if __name__=='__main__':main()
