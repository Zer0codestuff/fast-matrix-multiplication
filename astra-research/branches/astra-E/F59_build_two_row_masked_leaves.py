"""A change of basis exposes many exact rank-one B factors to the known F46 short-square masks."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from flint import fmpq_mat
from sympy import Matrix,eye
import json,sys,time
from F04_materialize_grouped_outer import from_file,put
from compose_E20_exact_rectangular import pack
p=Path(__file__).parent

def asmat(V,d):return fmpq_mat([[V.get(i*d[1]+j,0)for j in range(d[1])]for i in range(d[0])])

def run():
 t0=time.time();J=json.loads((p/'F55-E35-TWO-ROW-LOW-RANK-PLANES-QUICK-n25.json').read_text());q=tuple(J['shape']);A,V=from_file(p.parents[2]/J['source'],q);assert A==q
 def fm(A):return fmpq_mat([[str(z)for z in R]for R in A.tolist()]);
 for n in (20,10):
   X=J['best'][str(n)];U=Matrix(X['row_basis']).T;Z=[U[:,i]for i in range(2)];assert U.rank()==2
   for i in range(22):
      e=eye(22)[:,i];T=Matrix.hstack(*Z,e)
      if T.rank()>len(Z):Z.append(e)
   assert len(Z)==22;G=Matrix.hstack(*Z[2:],*Z[:2]);assert G.det()
   A0=list(Matrix(X['column_space_basis']).nullspace());assert len(A0)>=22-n;B0=A0[:22-n];J1=B0.copy()
   for i in range(22):
     z=eye(22)[:,i];M=Matrix.hstack(*J1,z)
     if M.rank()>len(J1):J1.append(z)
   K0=list(range(2,22))if n==20 else list(range(2,22,2));E0=[i for i in range(22)if i not in K0];C0=[None]*22
   for a,b in zip(E0,range(len(E0)),strict=True):C0[a]=J1[b]
   for a,b in zip(K0,range(len(E0),22),strict=True):C0[a]=J1[b]
   H=Matrix.hstack(*C0);assert H.det();Id=fmpq_mat([[int(i==j)for j in range(23)]for i in range(23)]);A0,B0,C0=fm(G),fm(H),Id
   Gs=[C0,A0,B0];Is=[V.inv()for V in Gs];O=[];kept=[];drops=[]
   for t,(w,S)in enumerate(V):
      Z=[]
      for j,V0 in enumerate(S):
         k=(j+1)%3;B=Is[j]*asmat(dict(V0),(q[j],q[k]))*Gs[k]
         if j==1:
            for k0 in K0:B[20,k0]=0;B[21,k0]=0
         if not any(B.entries()):break
         Z.append({i:F(str(x))for i,x in enumerate(B.entries())if x})
      if len(Z)==3:O.append((w,tuple(Z)));kept.append(t)
      else:drops.append(t)
   assert set(X['drop_indices'])<=set(drops);assert len(kept)+len(drops)==5413;d,B=pack(q,O);assert d==q and len(B)==len(kept);rank=len(B)
   name=f'23x22x22_m{rank}_Q_F59-B-mask-rows20-21-width{n}.txt.gz';h=put(p/name,q,rank,iter(B));K=dict(source=J['source'],orientation=q,rank=rank,original=5413,masked_B_rows=[20,21],masked_B_cols=K0,gauge=[[[str(x)for x in V]for V in Q0.tolist()]for Q0 in (G,H)],det=[str(G.det()),str(H.det())],initial_certified_rays=len(X['drop_indices']),dropped=drops,sha256=h,name=name,seconds=time.time()-t0)
   (p/(name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(K,indent=2)+'\n');print({k:v for k,v in K.items()if k not in ('dropped','gauge')},flush=True)
if __name__=='__main__':run()
