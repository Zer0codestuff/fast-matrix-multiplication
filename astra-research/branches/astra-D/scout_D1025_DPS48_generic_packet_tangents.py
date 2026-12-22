#!/usr/bin/env python3
"""Check tangent rank away from the core base along exact coordinate-wise spectral packet arcs."""
from pathlib import Path
from itertools import product
from flint import nmod_poly
import numpy as np,json
from verify_D873_DPS48_full_tangent import mod
from scout_D1018_DPS48_core_stabilizer import inv,get

def main():
 P=1009;T,Ls=get(P);ren=[T[:,a].T for a in range(3)]
 O=json.loads(Path('verify-D1020-DPS48-four-independent-packet-arcs.json').read_text())['trials']
 A=json.loads(Path('scout-D1019-DPS48-packet-commutator-curves.json').read_text())
 def jac(A,all48=False):
    L= A.shape[-1]
    J=np.zeros((len(A),3,L,L,L,L),np.int64)
    for k,j in product(range(len(A)),range(L)):
       u,v,w=A[k]
       J[k,0,j,j,:,:]=np.outer(v,w);J[k,1,j,:,j,:]=np.outer(u,w);J[k,2,j,:,:,j]=np.outer(u,v)
    return mod(J.reshape(len(A)*3*L,L**3)%P,P).rank()
 E=np.einsum('ti,tj,tk->ijk',*T.transpose(1,0,2))%P
 stats=[]
 for n,K in enumerate(A):
    F,B,U=[ [i-32 for i in K[h]]for h in ('F','B','U') ];o=K['mode_order'];f=K['matching'];aa=np.array(K['alpha'],np.int64)
    AF,BF,CF=[ren[o[j]][:,S] for j,S in enumerate((F+B,F+B,B+U))]
    U0=inv(AF,P)@ren[o[0]][:,U]%P
    U1=inv(BF,P)@ren[o[1]][:,U]%P
    W=inv(CF,P)@ren[o[2]][:,F]%P
    assert not np.any(U1[:4]) and not np.any(W[4:])
    AI=np.diag(aa)%P;Ai=inv(AI,P)
    counts={}
    for t in range(1,P):
       rr=[[ -t,t*pow(1-2*t,-1,P),t*pow(1-2*t,-1,P),t],
           [ t,-t*pow(1-4*t,-1,P),t*pow(1-4*t,-1,P),t],
           [ -t,t,-t*pow(1+2*t,-1,P),t*pow(1+2*t,-1,P)],
           [ -t,t,-t*pow(1-2*t,-1,P),-t*pow(1-2*t,-1,P)]][n] if ((1-2*t)*(1-4*t)*(1+2*t))%P else None
       if rr is None:continue
       rr=np.array(rr,np.int64)%P
       M=np.stack([(np.diag(np.eye(4,dtype=np.int64)[j]) + sum(int(rr[k])*U0[4+j,k]*np.outer(U1[4:,k],W[:4,f[k]])for k in range(4)))@Ai%P for j in range(4)])
       H=(np.arange(1,5,dtype=np.int64)*aa)@M.reshape(4,16)%P
       Z=mod(H.reshape(4,4),P).charpoly().roots()
       if len(Z)!=4:continue
       H=H.reshape(4,4);SD=[]
       for q,mm in Z:
           NS,k=mod((H-int(q)*np.eye(4,dtype=np.int64))%P,P).nullspace()
           assert k==1;SD.append(np.array([int(NS[i,0])for i in range(4)],np.int64))
       S=np.stack(SD,axis=1);SI=inv(S,P)
       D=np.array([SI@w@S%P for w in M]);assert np.count_nonzero(D)==np.count_nonzero(np.diagonal(D,axis1=-1,axis2=-2))
       A1=T.copy()
       for i in range(4):
          A1[F[f[i]],o[1]]=(A1[F[f[i]],o[1]]+rr[i]*U0[f[i],i]*A1[U[i],o[1]])%P
          A1[U[i],o[2]]=(A1[U[i],o[2]]-rr[i]*(CF[:,:4]@W[:4,f[i]]))%P
          A1[B[i],o[0]]=(AF[:,4:]@D[:,i,i])%P
          A1[B[i],o[1]]=(BF[:,4:]@S[:,i])%P
          A1[B[i],o[2]]=(CF[:,:4]@(SI@AI)[i])%P
       assert np.array_equal(np.einsum('ti,tj,tk->ijk',*A1.transpose(1,0,2))%P,E)
       r=jac(A1);counts[r]=counts.get(r,0)+1
       print('curve',n,'t',t,'rank',r,'base348',flush=True)
       if sum(counts.values())==6:break
    stats.append(dict(packet=n,ranks=counts))
 Path('scout-D1025-DPS48-generic-packet-tangents.json').write_text(json.dumps(dict(prime=P,trials=stats),indent=2)+'\n')
if __name__=='__main__':main()
