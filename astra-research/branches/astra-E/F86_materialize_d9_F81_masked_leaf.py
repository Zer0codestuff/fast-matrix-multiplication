"""Materialize the d=9 F81 change and its A-only companion."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from flint import fmpq_mat
from sympy import Matrix,eye
import json,sys,time
from F04_materialize_grouped_outer import from_file,put
from compose_E20_exact_rectangular import pack
from F77_materialize_coupled_native_A_C_bands import asmat,mf
p=Path(__file__).parent

def run(mode):
 joint=mode==1;only_c=mode==2
 t0=time.time();q=(18,18,19);d=9;L=d-1;X=2*d;source=p/'18x18x19_m3217_Q_odd_LITA_successive_defect_fill.txt.gz';T=[(a,tuple(b),c)for a,b,c in json.loads((p/(source.name.removesuffix('.txt.gz')+'-tags.json')).read_text())];_,V=from_file(source,q);K=[3,4,5];E=[15,16,17];F0=E if mode else [];S=E;Y=K
 Acols=[None]*18;Bcols=[None]*18
 e=eye(18);z=eye(19)
 def alpha(i):return e[:,L]+e[:,i]
 def beta(i):return alpha(i)-e[:,d+i]
 if not only_c:
  for h,i in zip(K,E,strict=True):Acols[i]=e[:,d]-e[:,d+h]
 D0=[];nullcol=[]
 for j in F0:D0.append((alpha if only_c else beta)(K[E.index(j)]))
 if D0:
  S0=Matrix.hstack(*D0).T
  if only_c:
   for i,j in enumerate(F0):
    a,b=S0.gauss_jordan_solve(eye(len(F0))[:,i]);Acols[j]=a.subs({k:0 for k in b})
  assert S0*Matrix.hstack(*(Acols[j] for j in F0))==eye(len(F0))
  aux=S0.nullspace()
 else:aux=list(e.columnspace())
 miss=[j for j in range(18)if Acols[j] is None];E0=[x for x in Acols if x is not None]
 for v in aux:
    if not miss:break
    if Matrix.hstack(*E0,v).rank()>len(E0):Acols[miss.pop(0)]=v;E0.append(v)
 assert all(a is not None for a in Acols);GI=Matrix.hstack(*Acols);assert GI.det()
 if D0:assert S0*GI==Matrix(len(F0),18,lambda a,b:int(F0[a]==b))
 for i,j in zip(S,Y,strict=True):Bcols[i]=e[:,d+j]
 for i,j in zip([i for i in range(18) if Bcols[i] is None],[j for j in range(18) if j not in {d+i for i in Y}],strict=True):Bcols[i]=e[:,j]
 GJ=(eye(18) if only_c else Matrix.hstack(*Bcols));assert GJ.det();per=list(range(19));row=9;per[row],per[X]=per[X],per[row];GC=z[:,per];G=[mf(g)for g in (GI,GJ,GC)];I=[g.inv()for g in G]
 mask=(set() if only_c else set(product(E,S)),set(),set(product([row],F0)));R={};dead=[]
 for i,(w,U) in enumerate(V):
   Z=[]
   for j,T0 in enumerate(U):
      k=(j+1)%3;A=I[j]*asmat(dict(T0),(q[j],q[k]))*G[k];J0={(a,b):F(str(A[a,b]))for a,b in product(range(q[j]),range(q[k]))if (a,b)not in mask[j] and A[a,b]}
      if not J0:break
      Z.append({a*q[k]+b:c for (a,b),c in J0.items()})
   if len(Z)==3:R[i]=(w,tuple(Z))
   else:dead.append(i)
 _,A1=pack(q,list(R.values()));R=dict(zip(R,A1,strict=True));N=len(R);assert N==([3193,3172,3190][mode]),N
 name=f'18x18x19_m{N}_Q_F86-d9-'+['short-A','short-A-long-C','long-C'][mode];H=put(p/(name+'.txt.gz'),q,N,iter(R.values()));J=dict(shape=q,rank=N,source=source.name,sha=H,artifact=name+'.txt.gz',A_mask_rows=[] if only_c else E,A_mask_cols=[] if only_c else S,C_mask_row=row,C_mask_cols=F0,projected_direct_drop=len(dead),dead_tags=[T[i]for i in dead],gauge=[[[str(x)for x in r]for r in z.tolist()]for z in (GI,GJ,GC)],det=[str(GI.det()),str(GJ.det()),str(GC.det())],seconds=time.time()-t0);(p/(name+'-certificate.json')).write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('gauge','dead_tags')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
