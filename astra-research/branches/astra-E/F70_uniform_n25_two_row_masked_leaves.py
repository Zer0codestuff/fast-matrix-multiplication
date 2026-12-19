"""Instantiate F66's uniform theorem on the native strong E35 n25 leaves."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from flint import fmpq_mat
from sympy import Matrix,eye
import json,sys,time
from F04_materialize_grouped_outer import from_file,put
from compose_E20_exact_rectangular import pack
from F51_short_square_band_rays import rank1
p=Path(__file__).parent

def asmat(V,d):return fmpq_mat([[V.get(i*d[1]+j,0)for j in range(d[1])]for i in range(d[0])])

def run():
 t0=time.time();source=p/'24x24x25_m6809_Q_odd_LITA_successive_defect_fill.txt.gz';T=json.loads((p/(source.name.removesuffix('.txt.gz')+'-tags.json')).read_text());q=(25,24,24);A,V=from_file(source,q);assert A==q
 def fm(A):return fmpq_mat([[str(z)for z in R]for R in A.tolist()]);
 for n in (11,22):
   Z=[];S=[];labels={3,4};d=12;L=11
   for i,(tag,Y,s)in enumerate(T):
      if tag=='tri' and tuple(Y)==(0,2,3) and s==1 and n>=d+1:S.append(i)
      if not Y or Y[0]not in labels:continue
      if tag=='edge' and s in (0,3) and (n>=d or Y[1]<L):S.append(i)
      if tag=='column' and s==4 and (n>=d or Y[1]<L):S.append(i)
      if (tag=='vert' and s in (1,3))or(tag=='boundary' and s==15 and n>=d):S.append(i)
   assert len(S)==(64 if n==11 else 75),len(S)
   R=[rank1(V[i][1][1],24)for i in S];assert all(R);A0=sorted({u for u,v in R});assert len(A0)==2;C1=sorted({v for u,v in R});U=Matrix(A0).T;I=[U[:,i]for i in range(2)];assert U.rank()==2
   for i in range(24):
      e=eye(24)[:,i];T0=Matrix.hstack(*I,e)
      if T0.rank()>len(I):I.append(e)
   assert len(I)==24;G=Matrix.hstack(*I[2:],*I[:2]);assert G.det()
   A0=list(Matrix(C1).nullspace());assert len(A0)>=24-n;B0=A0[:24-n];J1=B0.copy()
   for i in range(24):
     z=eye(24)[:,i];M=Matrix.hstack(*J1,z)
     if M.rank()>len(J1):J1.append(z)
   K0=list(range(2,24))if n==22 else list(range(2,24,2));E0=[i for i in range(24)if i not in K0];C0=[None]*24
   for a,b in zip(E0,range(len(E0)),strict=True):C0[a]=J1[b]
   for a,b in zip(K0,range(len(E0),24),strict=True):C0[a]=J1[b]
   H=Matrix.hstack(*C0);assert H.det();Id=fmpq_mat([[int(i==j)for j in range(25)]for i in range(25)]);A0,B0,C0=fm(G),fm(H),Id
   Gs=[C0,A0,B0];Is=[V.inv()for V in Gs];O=[];kept=[];drops=[]
   for t,(w,S0)in enumerate(V):
      Z=[]
      for j,V0 in enumerate(S0):
         k=(j+1)%3;B=Is[j]*asmat(dict(V0),(q[j],q[k]))*Gs[k]
         if j==1:
            for k0 in K0:B[22,k0]=0;B[23,k0]=0
         if not any(B.entries()):break
         Z.append({i:F(str(x))for i,x in enumerate(B.entries())if x})
      if len(Z)==3:O.append((w,tuple(Z)));kept.append(t)
      else:drops.append(t)
   assert set(S)<=set(drops);assert len(kept)+len(drops)==6809;d0,B=pack(q,O);assert d0==q and len(B)==len(kept);rank=len(B)
   name=f'25x24x24_m{rank}_Q_F70-B-mask-rows22-23-width{n}.txt.gz';h=put(p/name,q,rank,iter(B));K=dict(source=source.name,orientation=q,rank=rank,original=6809,masked_B_rows=[22,23],masked_B_cols=K0,gauge=[[[str(x)for x in V]for V in Q0.tolist()]for Q0 in (G,H)],det=[str(G.det()),str(H.det())],initial_certified_rays=len(S),dropped=drops,sha256=h,name=name,seconds=time.time()-t0)
   (p/(name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(K,indent=2)+'\n');print({k:v for k,v in K.items()if k not in ('dropped','gauge')},flush=True)
if __name__=='__main__':run()
