"""Full Jacobian and physical tangent rank of the public exact 32-term 2×4×5 algorithm."""
from contextlib import redirect_stdout
import io,itertools,json,time
from pathlib import Path
from flint import nmod_mat
with redirect_stdout(io.StringIO()):
 from audit_D107_public_M425_upper32 import scheme
D=[8,20,10]; S=[0,8,28,38]; dim=[2,4,5];r=32
Z=[[[int(2*x)for x in leg]for leg in t]for t in scheme]
def J_cols():
 for i,(u,v,w) in enumerate(Z):
  U=[[(k,x)for k,x in enumerate(z)if x]for z in (u,v,w)]
  for h,d in enumerate(D):
   e,g=[z for z in range(3)if z!=h]
   for j in range(d):
    col=[0]*1600
    z=[0,0,0];z[h]=j
    for (a,x),(b,y) in itertools.product(U[e],U[g]):
     z[e]=a;z[g]=b;col[(z[0]*20+z[1])*10+z[2]]=x*y
    yield col
def gauges():
 for i,T in enumerate(Z):
  for h in (1,2):
   col=[0]*(r*38)
   for j,x in enumerate(T[0]):col[i*38+j]=x
   for j,x in enumerate(T[h]):col[i*38+S[h]+j]=-x
   yield col
 for a,m in enumerate(dim):
  p=(a-1)%3
  for i,j in itertools.product(range(m),repeat=2):
   col=[0]*(r*38)
   for time,T in enumerate(Z):
    # E_{ij} left multiplies factor a; it right multiplies previous factor with a negative sign.
    for q in range(dim[(a+1)%3]):
     col[time*38+S[a]+i*dim[(a+1)%3]+q]+=T[a][j*dim[(a+1)%3]+q]
    for q in range(dim[p]):
     col[time*38+S[p]+q*m+j]-=T[p][q*m+i]
   yield col
if __name__=='__main__':
    t0=time.time();Q=list(J_cols());G=list(gauges());assert len(Q)==r*38 and len(G)==109
    L=[]
    for p in (101,103):
     j=nmod_mat(Q,p);g=nmod_mat(G,p)
     k=j.rank();l=g.rank()
     assert (g*j)==nmod_mat(len(G),1600,p)
     L.append({'prime':p,'full_tangent_jacobian_rank':k,'gauge_generator_rank':l,'ambient_variable_count':len(Q),'mod_tangent_dimension':len(Q)-k,'mod_generator_in_jacobian_kernel':True})
     print(L[-1],time.time()-t0,flush=True)
    # Homogeneous target is invariant over Q under the exact group, so mod-p ranks lower-bound the
    # respective Q ranks and suffice when their sum hits the ambient dimension.
    out={'ranks':L,'saturation_proven_if_true':all(q['full_tangent_jacobian_rank']+q['gauge_generator_rank']==len(Q) for q in L),'seconds':time.time()-t0}
    Path('binary425-D116-alphaevolve-jacobian-orbit.json').write_text(json.dumps(out,indent=2)+'\n')
