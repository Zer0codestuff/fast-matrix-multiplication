"""Independent exact mod-prime rank lower for the full quadratic companion map at c411."""
from collections import defaultdict
from itertools import product,combinations
from pathlib import Path
from array import array
import json,time,sys
from flint import nmod_mat,fmpq
from F243_pair_splitting_branch_arc_scout import prepare
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,rows0,cols0,pv
from F175_r45_independent_receiver_atlas import p
def run(lift,arc):
 tt=time.perf_counter();J,q,T,D,G,ig,Sc,base,H,V,JC,size=prepare(lift,65521);A,B,C=D;n=len(T);N=len(JC);ds=sum(D);off=B+C;pr=65521
 r0=json.load(open(arc))['records'][0];assert r0['exact'];D0=fmpq(r0['denominator'][1])
 V0=[]
 for u in r0['numerators']:
    A0={i:fmpq(w)for i,w in u};V0.append(A0.get(1,0)-D0*A0.get(0,0))
 assert len(V0)==N
 mod=lambda w:rational_mod(w,pr)
 def mk(U):
    z=lambda u:[(i,x)for i,x in enumerate(u)if x]
    return [[z(U[g*A:(g+1)*A]),z(U[size+g*off:size+g*off+B]),z(U[size+g*off+B:size+(g+1)*off])]for g in range(n)]
 x0=mk(list(map(mod,V0)));b0=mk(list(map(mod,base)))
 rr=p/'F243-C411-FULL-A-RIGHT-INVERSE-65521.bin';a=json.load(open(rr.with_suffix('.json')));u=a['cols'];r=a['rows'];D0=array('H')
 with rr.open('rb') as f:D0.fromfile(f,len(u)**2)
 inv=nmod_mat(len(u),len(u),D0.tolist(),pr);del D0
 JJ=[[(i,mod(w))for i,w in W if mod(w)]for W in JC]
 def sparse(P0):
    X={int(i):mod(fmpq(w))for i,w in P0};return [X.get(g*ds+j,0)for g in range(n)for j in range(A)]+[X.get(g*ds+A+j,0)for g in range(n)for j in range(off)]
 Q0=[]
 for X in J['tangent']:
    w0=mk(sparse(X));W=defaultdict(int)
    for z in range(n):
       for a,b in combinations(range(3),2):
          k=3-a-b
          for A1,A2 in [(x0,w0),(w0,x0)]:
             U=b0[z][:];U[a]=A1[z][a];U[b]=A2[z][b]
             for (i,u0),(j,v0),(k0,w) in product(*U):W[(i*B+j)*C+k0]+=u0*v0*w
    y=inv*nmod_mat(len(r),1,[W[i]%pr for i in r],pr)
    for i,b in enumerate(y.entries()):
       if not b:continue
       for j,v in JJ[u[i]]:W[j]-=int(b)*v
    assert all(not W[i]%pr for i in r)
    Q0.append({k:w%pr for k,w in W.items()if w%pr})
 R=nmod_mat(V,len(Q0),[X.get(i,0)for i in range(V)for X in Q0],pr)
 I=pv(R);W=cols0(R,I,pr);J0=pv(W.transpose());b=int(rows0(W,J0,pr).det());assert b
 O=dict(exact_rank_lower=len(I),prime=pr,rank_J=len(u),rows=J0,cols=I,det_mod=b,source=J['source'],arc=Path(arc).name,scope='Full cokernel projected polarization at the derivative of an actual split arc. This nonzero minor proves a characteristic-zero lower bound on the number of independent linear parts in the divided residual branch equations, provided the smooth paired hypersurface has been certified. Not a tensor rank claim.')
 (p/'F269-C411-FULL-QUADRIC-COMPANION-RANK.json').write_text(json.dumps(O,indent=2)+'\n');print(O,time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
