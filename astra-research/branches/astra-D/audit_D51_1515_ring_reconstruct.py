"""Reconstruct the size 9x12x24 cited rank 1515 and distinguish Q from integral scope."""
from fractions import Fraction as F
from itertools import product,accumulate
from collections import defaultdict,Counter
from pathlib import Path
import json,sys,hashlib,time
from audit_D51_serendip_public_leaf import BASES,pbase,here
from audit_D51_materialize_integral import dense
from audit_D43_materialize_dyadic_6d_witness import atom,orient,normal,save,kron
D=Path(__file__).parent
K0=(9,12,24);J=json.loads((D/'audit_D51_serendip_public_leaf_plan.json').read_text())[0][0];P=tuple(J['outer'])*1
Q,T=orient(dense(pbase/'serendipitous_base'/J['outer_file']),P);assert Q==(3,4,8)
F0='known/section6/3x3x6-r40-smirnov13-d246191.json';W0='known/section3/3x3x3-r23-laderman76-566314c.json'

def group(j,g,M,T,L,sc):
 Q=(M[j],M[(j+1)%3],M[(j+2)%3]);d=(3,3,3);P0=tuple(x*3 for x in Q);B=[list(accumulate((0,*([3]*x))))for x in Q]
 V=[]
 for b in g:
  w,U=T[b];X=[{divmod(k,Q[(a+1)%3]):F(v)for k,v in U[(j+a)%3]}for a in range(3)];X[1]={k:v*w for k,v in X[1].items()};V.append(X)
 assert all(Z[0]==V[0][0]for Z in V)
 Lh=(3,3,3*len(g));V0=orient(L,Lh)[1]
 def emb(j,a,b,h):
  x=(j+1)%3
  if j==0:X=V[0][0];s=F(1)
  elif j==1:X=V[b//3][1];s=sc[b//3];b%=3
  else:X=V[a//3][2];s=1/sc[a//3];a%=3
  return [((B[j][i]+a)*P0[x]+B[x][k]+b,v*s)for (i,k),v in X.items()]
 H=[[emb(j,a,b,len(g))for a,b in product(range(Lh[j]),range(Lh[(j+1)%3]))]for j in range(3)]
 for w,U in V0:
  L0=[None]*3
  for a,X in enumerate(U):
   z=defaultdict(F)
   for b,v in X:
    for i,s in H[a][b]:z[i]+=s*v
   r,Y=normal(list(z.items()));assert r;L0[(j+a)%3]=Y;w*=r
  yield w,tuple(L0)

if __name__=='__main__':
 t=time.time();L=atom(F0);file=next((pbase/'serendipitous_base').glob('3x3x3_m23_*_ZT.json'));S=dense(file);N=[];G=Counter();seen=set();J0=[]
 for s,j,g,h,r in J['groups']:
  assert not seen.intersection(g) and len(g)==2;seen.update(g)
  opts=[(F(1),F(z,1))for z in (-4,-2,-1,1,2,4)]+[(F(1),F(z,2))for z in (-1,1)]+[(F(1,2),F(z,1))for z in (-2,-1,1,2)]
  W=[]
  for x in opts:
   Z=list(group(j,g,Q,T,L,x));assert len(Z)==40;C=Counter(w.denominator for w,U in Z);W.append((sum(v for k,v in C.items()if k>1),x,Z,C))
  s,x,Z,C=min(W,key=lambda z:z[0]);N.extend(Z);G.update(C);J0.append(dict(indices=g,common_axis=j,nonintegral_products=s,scalings=list(map(str,x)),denominator_census=C))
 for j in sorted(set(range(len(T)))-seen):
  H,N0=kron((Q,[T[j]]),S);assert H==K0;N.extend(N0);G.update(w.denominator for w,U in N0)
 assert len(N)==1515
 path='9x12x24_m1515_Q_D51-cited-leaf-reconstruction';sha=save(D/(path+'.txt.gz'),K0,len(N),N)
 O=dict(shape=K0,rank=len(N),selected_outer=J['outer_file'],leaf_sources=[F0,file.name],public_cite_claim_class='Z',exact_coefficient_class_of_this_construction='Q' if len(G)>1 else 'Z',denominator_census=G,group_scaling_menu_size=len(opts),groups=J0,sha256_uncompressed=sha,seconds=time.time()-t)
 (D/(path+'-certificate.json')).write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k!='groups'},flush=True)
