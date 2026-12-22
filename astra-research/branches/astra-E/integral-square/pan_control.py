#!/usr/bin/env python3
"""Independent exact tape for the published Sedoglavic/Pan 4,551 ordinary control."""
from square import *
from itertools import product

def pan_pair(n):
 r=n**3+3*n*n
 U,V,W=[np.zeros((r,2,n,n),dtype=np.int64)for _ in range(3)]
 t=0
 for i,j,k in product(range(n),repeat=3):
    U[t,0,i,j]=U[t,1,j,k]=V[t,0,j,k]=V[t,1,k,i]=W[t,0,i,k]=W[t,1,j,i]=1;t+=1
 for k,i in product(range(n),repeat=2):
    U[t,0,i,:]=U[t,1,:,k]=V[t,1,k,i]=1;W[t,0,i,k]=-1;t+=1
 for j,k in product(range(n),repeat=2):
    U[t,1,j,k]=V[t,0,j,k]=1;W[t,0,:,k]=W[t,1,j,:]=-1;t+=1
 for i,j in product(range(n),repeat=2):
    U[t,0,i,j]=V[t,0,j,:]=V[t,1,:,i]=1;W[t,1,j,i]=-1;t+=1
 assert t==r
 return U,V,W

def lift_pair(L,R,tape):
    F=[]
    for a,b,w in zip(L,R,tape,strict=True):
        l=np.stack([a,b])
        z=np.einsum('vij,tvkl->tikjl',l,w)
        m,n=a.shape;u,v=w.shape[-2:]
        F.append(z.reshape(len(w),m*u,n*v))
    return F

def build_control(data):
 S,s=source(2,data);I,q=source(5,data)
 t=kron(S,I);J=pan_pair(10)
 assert len(t[0])==651 and len(J[0])==1300
 L=[lift_pair([z[a]for z in S],[z[b]for z in S],J)for a,b in [(0,1),(2,3),(4,5)]]
 L.append(kron([u[6:7]for u in S],t))
 out=[np.concatenate(g)for g in zip(*L,strict=True)]
 assert len(out[0])==4551
 return out,dict(outer=s,leaf=q,remaining='7×93 = 651',paired='3×1300',
    pair_code_reference='https://github.com/solven-eu/matmulcatalog/blob/653761667cd7ff33c6e525b500c00ef89f4f2e1a/src/main/java/eu/solven/matmul/papers/pan1978/PanPairProduct.java',
    pair_code_sha256=sh(H/'PanPairProduct.public.java'))
def main():
  A,meta=build_control(load());z=output(A,20,'control',meta)
  p=H/'control-pan-4551-replay.json';p.write_text(json.dumps(z,indent=2)+'\n');print(p,sh(p))
if __name__=='__main__':main()
