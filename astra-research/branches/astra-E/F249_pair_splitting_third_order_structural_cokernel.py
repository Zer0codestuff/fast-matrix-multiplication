"""Third-order obstruction invariant under all second-order corrections for selected splitting directions."""
from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
from array import array
import json,time,sys
from flint import nmod_mat,fmpq
from F243_pair_splitting_branch_arc_scout import prepare
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
from F175_r45_independent_receiver_atlas import p

def run(lift,prime):
  tt=time.perf_counter();J,q,T,d,G,ig,Sc,base,H,V,JC,size=prepare(lift,prime);A,B,C=d;n=len(T);off=B+C;NN=len(JC);n0=sum(d);O=[0,A,A+B]
  R=json.loads((p/'F239-C411-STRUCTURAL-BINARY-TANGENT-QUADRICS-cap1.json').read_text());targets=[tuple(z['coordinate'])for z in R['split_quadrics']];assert len(targets)==128
  right=p/'F243-C411-FULL-A-RIGHT-INVERSE-65521.bin';jp=right.with_suffix('.json')
  D=json.loads(jp.read_text());u=D['cols'];r=D['rows'];D0=array('H')
  with right.open('rb') as f:D0.fromfile(f,len(u)**2)
  inv=nmod_mat(len(u),len(u),D0.tolist(),prime);del D0
  mod=lambda q:rational_mod(q,prime)
  X=[[mod(w)for A0 in W for w in A0.entries()]for W in T]
  K=nmod_mat(n*n0,len(J['tangent']),prime)
  for j,W in enumerate(J['tangent']):
     for i,w in W:K[i,j]=mod(fmpq(w))
  def data(x,r0=None):
      return [[x[i*A+k]for k in range(A)]+x[size+i*off:size+(i+1)*off]for i in range(n)]
  def square(X,V):
     Q=defaultdict(int)
     for g,(A0,B0) in enumerate(zip(X,V,strict=True)):
        for i,j in combinations(range(3),2):
           k=3-i-j;F=[]
           for h in range(3):
              Z=A0 if h==k else B0;F.append([(a,w)for a,w in enumerate(Z[O[h]:O[h]+d[h]])if w])
           for (a,x),(b,y),(c,z) in product(*F):Q[(a*B+b)*C+c]+=x*y*z
     return Q
  def coeff_form(a,v0):
     f=defaultdict(int);cn=0
     for g,(U,V) in enumerate(zip(X,v0,strict=True)):
        i,j,k=[a[s]+O[s]for s in range(3)]
        cn+=V[i]*V[j]*V[k]
        for x,y,z in [(i,j,k),(i,k,j),(j,k,i)]:
           if U[z]:
              f[g*n0+x]+=U[z]*V[y];f[g*n0+y]+=U[z]*V[x]
     return f,cn
  W=[]
  for tag in range(9):
    u0=H(tag);v0=data([mod(w)for w in u0]);Q=square(X,v0)
    z=[0]*NN;sol=inv*nmod_mat(len(r),1,[-Q.get(i,0)%prime for i in r],prime)
    for i,k in enumerate(u):z[k]=int(sol[i,0])
    jj=defaultdict(int)
    for j,w in enumerate(z):
       if w:
          for k,v in JC[j]:jj[k]+=w*mod(v)
    assert not any((jj[i]+Q[i])%prime for i in set(jj)|set(Q))
    w0=data(z);ff=[];g=[]
    for a in targets:
       M,c=coeff_form(a,v0);ff.append(M);g.append((c+sum(w*w0[i//n0][i%n0]for i,w in M.items()))%prime)
    U0=nmod_mat(len(targets),n*n0,prime)
    for i,M in enumerate(ff):
       for j,v in M.items():U0[i,j]=v%prime
    R=U0*K;rk=R.rank();S=nmod_mat([list(map(int,t))+[v]for t,v in zip(R.tolist(),g,strict=True)],prime);ra=S.rank()
    assert rk==29 and ra in(29,30)
    rec=dict(probe=tag,companion_rank=rk,augmented_structural_rank=ra,provably_obstructed=(ra>rk));W.append(rec);print(rec,time.perf_counter()-tt,flush=True)
  W0=dict(source=J['source'],prime=prime,structural_zero_rows=len(targets),records=W,seconds=time.perf_counter()-tt,scope='For the selected splitting first-order directions verify a feasible second-order solution and test every second-order tangent correction using structural Jacobian-zero rows. Correction rank exactly29 over Q by companion ray rank F239 and lambda=1, and also rank29 modulo p. An augmentation rank30 thus proves third-order obstruction over Q independent of chosen second-order correction. Not a uniform search over other directions.')
  (p/'F249-C411-PAIR-SPLITTING-THIRD-ORDER-ALL-CORRECTIONS.json').write_text(json.dumps(W0,indent=2)+chr(10))
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521)
