"""Physically reconstruct all cited F81 leaf prices at their exact dimensions."""
from pathlib import Path
from fractions import Fraction as F
import hashlib,json
import numpy as np
from F04_materialize_grouped_outer import put
from compose_E20_exact_rectangular import pack,kron,permute,Smirnov40
p=Path(__file__).parent
r=p.parents[2]/'.local/ref/FastMatrixMultiplication/schemes/known'

def dump(Z,src):
 h,T=Z;n=len(T);dest=p/('x'.join(map(str,h))+f'_m{n}_Q_F86-stock.txt.gz');a=dict(shape=h,rank=n,artifact=dest.name,sha=put(dest,h,n,iter(T)),source=src);print(a,flush=True);return a

def leg(T):return {j:F(z) for j,z in enumerate(T) if F(z)}

def exported(f):
 J=json.loads(f.read_text());h=tuple(J['n']);n=J['m'];m=(h[0]*h[1],h[1]*h[2],h[2]*h[0]);A=list(zip(*(J[k] for k in 'uvw'),strict=True))
 assert len(A)==n and all(tuple(map(len,T))==m for T in A)
 return pack(h,[(F(1),tuple(leg(V)for V in W))for W in A])

def run():
 J=[];S,src=Smirnov40();Z=permute(S,(2,0,1));assert Z[0]==(6,3,3)
 for h,n,f in [((15,18,18),2720,r/'alpha_evolve/3x5x6_m68_mod0.json'),((15,15,18),2320,r/'alpha_tensor/3x5x5_m58_ZT.json')]:
   K=exported(f);R=kron(permute(K,(1,2,0)),permute(S,(0,1,2)));assert tuple(sorted(R[0]))==h and len(R[1])==n
   R=permute(R,tuple(sorted(range(3),key=lambda j:R[0][j])));J.append(dump(R,dict(source_facts=[src,f.name],raw_checksum=hashlib.sha256(f.read_bytes()).hexdigest())))
 for name in ('15x15x19-r2482','15x18x19-r2918'):
    f=p/f'F86-public-{name}.json';R=json.loads(f.read_text());h=tuple(R['n']);n=R['m'];T=[]
    for i in range(n):
       V=[]
       for j,k in enumerate('uvw'):
          U=R[k+'_sparse'][str(i)];V.append({t:F(s)for t,s in zip(U['i'],U['c'],strict=True)})
       T.append((F(1),tuple(V)))
    J.append(dump(pack(h,T),dict(source_facts=[f.name],raw_checksum=hashlib.sha256(f.read_bytes()).hexdigest())))
 f=p/'F86-public-18x18x18_r3022.npz';A=np.load(f);D=json.loads(str(A['metadata_json']));h=tuple(D['tensor']);n=D['rank'];T=[]
 arr={k:[A[k+'_'+s]for s in ('indptr','indices','numerators','denominators')]for k in 'uvw'}
 for j in range(n):
    W=[]
    for k in 'uvw':
       I,B,U,V=arr[k];D0={}
       for y in range(int(I[j]),int(I[j+1])):
          x=int(B[y]);x=x%18*18+x//18 if k=='w' else x;D0[x]=F(int(U[y]),int(V[y]))
       W.append(D0)
    T.append((F(1),tuple(W)))
 J.append(dump(pack(h,T),dict(source_facts=[f.name,D],raw_checksum=hashlib.sha256(f.read_bytes()).hexdigest())))
 (p/'F86-all-stock-leaves-certificate.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run()
