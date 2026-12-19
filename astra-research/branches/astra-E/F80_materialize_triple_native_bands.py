"""Exact d8 masked witnesses combining short native A stars and strong long native C on compatible shared I bases."""
from pathlib import Path
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
from flint import fmpq_mat
from sympy import Matrix,eye
import json,sys,time
from F04_materialize_grouped_outer import from_file,put
from compose_E20_exact_rectangular import pack
from F51_short_square_band_rays import rank1
from merge_weighted_pairs_exact import norm,normalize
p=Path(__file__).parent

def asmat(V,d):return fmpq_mat([[V.get(i*d[1]+j,0)for j in range(d[1])]for i in range(d[0])])
def mf(M):return fmpq_mat([[str(z)for z in R]for R in M.tolist()]);

def run(r):
 t0=time.time();q=(16,16,17);d=8;L=7;X=16;source=p/'16x16x17_m2385_Q_odd_LITA_successive_defect_fill.txt.gz';T=[(a,tuple(b),c)for a,b,c in json.loads((p/(source.name.removesuffix('.txt.gz')+'-tags.json')).read_text())];_,V=from_file(source,q);K=[3,4];E=[14,15];F0=list(range(8-r))+E[:r];assert len(F0)==8 and len(set(F0)&set(E))==r;S=list(range(7));Y=list(range(7));
 Acols=[None]*16;L0=[None]*16;
 def alpha(i):return eye(16)[:,L]+(eye(16)[:,i]if i<L else eye(16)[:,i]*0)
 def beta(i):return alpha(i)-eye(16)[:,d+i]
 for h,i in zip(K,E,strict=True):Acols[i]=eye(16)[:,d]-eye(16)[:,d+h]
 D0=[];nullcol=[];i=0
 for j in F0:
    if j in E:D0.append(beta(K[E.index(j)]))
    else:D0.append(alpha(i));i+=1
 S0=Matrix.hstack(*D0).T
 for at,j in enumerate(F0):
    target=eye(8)[:,at];
    if Acols[j] is not None:assert S0*Acols[j]==target
    else:
       y,z=S0.gauss_jordan_solve(target);Acols[j]=y.subs({i:0 for i in z});assert S0*Acols[j]==target
 for j in range(16):
    if j not in F0 and Acols[j] is not None:assert S0*Acols[j]==Matrix.zeros(8,1)
 skip=[i for i in range(16)if Acols[i] is None];E0=[x for x in Acols if x is not None]
 for z in S0.nullspace():
    if not skip:break
    if Matrix.hstack(*E0,z).rank()>len(E0):Acols[skip.pop(0)]=z;E0.append(z)
 assert all(x is not None for x in Acols);GI=Matrix.hstack(*Acols);assert GI.det();assert S0*GI==Matrix(8,16,lambda a,b:int(F0[a]==b))
 B_rows=list(range(7,15));cols=[d+j for j in Y]+list(range(8))+[15];assert len(cols)==16 and len(set(cols))==16;GJ=Matrix.hstack(*[eye(16)[:,j]for j in cols]);assert GJ.det()
 GK=eye(17);GK[X,0]=-1;GK[X,L]=-1;assert GK.det()==1
 G=[mf(g)for g in (GI,GJ,GK)];I=[g.inv()for g in G]
 assert set(Y)==set(S);mask=(set(product(E,S)),set(product(B_rows,[X])),set(product([X],F0)));R={};dead=[]
 for i,(w,U) in enumerate(V):
   Z=[]
   for j,T0 in enumerate(U):
      k=(j+1)%3;A=I[j]*asmat(dict(T0),(q[j],q[k]))*G[k];J0={(a,b):F(str(A[a,b]))for a,b in product(range(q[j]),range(q[k]))if (a,b)not in mask[j] and A[a,b]}
      if not J0:break
      Z.append({a*q[k]+b:c for (a,b),c in J0.items()})
   if len(Z)==3:R[i]=(w,tuple(Z))
   else:dead.append(i)
 idx={z:i for i,z in enumerate(T)};pairs=[]
 A0,A1=pack(q,list(R.values()));R=dict(zip(R,A1,strict=True))
 for h,j in zip(K,E,strict=True):
     i=idx[('column',(h,L),4)];l=idx[('column',(h,d),4)];
     if j in F0:assert i in dead and l in dead;continue
     wa,U=R[i];wb,W=R.pop(l);x,a=norm(U[0]);y,b=norm(W[0]);s,c=norm(U[2]);t,e=norm(W[2]);assert x==y and s==t;Z=defaultdict(F)
     for m,k in U[1]:Z[m]+=wa*a*c*k
     for m,k in W[1]:Z[m]+=wb*b*e*k
     w,V1=normalize(Z);assert w;R[i]=(w,(x,tuple(V1),s));pairs.append((T[i],T[l]))
 assert len(pairs)==2-r;N=len(R);assert N<=2385-(123-7*r),N
 name=f'16x16x17_m{N}_Q_F80-triple-native-bands-overlap{r}';H=put(p/(name+'.txt.gz'),q,N,iter(R.values()));J=dict(shape=q,rank=N,overlap=r,source=source.name,sha=H,artifact=name+'.txt.gz',A_mask_rows=E,A_mask_cols=S,B_mask_rows=B_rows,B_mask_col=X,C_mask_row=X,C_mask_cols=F0,projected_direct_drop=len(dead),merged=len(pairs),pairs=pairs,gauge=[[[str(x)for x in r]for r in z.tolist()]for z in (GI,GJ,GK)],det=[str(GI.det()),str(GJ.det()),str(GK.det())],seconds=time.time()-t0);(p/(name+'-certificate.json')).write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k!='gauge'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
