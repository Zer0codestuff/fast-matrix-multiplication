"""Joint exact surfaces between one grouped A mover and each fixed-A direction."""
from itertools import product
from collections import defaultdict,Counter
from pathlib import Path
from array import array
import json,time,sys
from fractions import Fraction
from flint import nmod_mat,fmpq,fmpq_mpoly_ctx
from F242_grouped_A_moving_exact_curves import prepare
from F225_seventh_parameter_pair_atlas import approx,pairs,sub
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
from F175_r45_independent_receiver_atlas import p

def run(lift,cert,mover,order):
  tt=time.perf_counter();J,q,T,d,G,ig,Sc,base,H,V,JC,size=prepare(lift,65521);prime=65521;A,B,C=d;n=len(T);off=B+C;NN=len(JC)
  right=p/'F242-C411-GROUPED-A-RIGHT-INVERSE-65521.bin';jp=right.with_suffix('.json')
  D=json.loads(jp.read_text());u=D['cols'];r=D['rows'];D0=array('H')
  with right.open('rb') as f:D0.fromfile(f,len(u)**2)
  inv=nmod_mat(len(u),len(u),D0.tolist(),prime);del D0
  JJ=[[(i,rational_mod(x,prime))for i,x in U if rational_mod(x,prime)]for U in JC]
  C0=json.loads(Path(cert).read_text())['records'][-1];F0=C0['surfaces'][0];den={tuple(a):fmpq(w)for a,w in F0['denominator']};P=[{tuple(a):fmpq(w)for a,w in U}for U in F0['numerators']];o=(0,)*7
  def fixed_axis(k):
      e=tuple(int(i==k)for i in range(7));dz=den.get(e,0)
      return [fmpq(0)]*size+[A0.get(e,0)-dz*A0.get(o,0)for A0 in P]
  Sc0=[rational_mod(w,prime)for w in Sc];C1=[rational_mod(x,prime)for x in base]
  def mk(U):
     S0=lambda a:[(i,x)for i,x in enumerate(a)if x]
     return [(S0(U[ig[g]*A:(ig[g]+1)*A]),S0(U[size+g*off:size+g*off+B]),S0(U[size+g*off+B:size+(g+1)*off])) for g in range(n)]
  def exact(D,U):
     R=defaultdict(lambda:ctx.constant(0));L=mk(U)
     for g,(X,Y,Z) in enumerate(L):
        for (i,u),(j,v),(k,w) in product(X,Y,Z):R[(i*B+j)*C+k]+=Sc[g]*u*v*w
     goal={((i*q[1]+j)*B+j*q[2]+k)*C+k*q[0]+i:D*D*D for i,j,k in product(*map(range,q))}
     return {k:w for k,w in R.items()if w}==goal,len(R)
  ctx=fmpq_mpoly_ctx.get(('x','y'))
  matrix=[C1,[rational_mod(w,prime)for w in H(mover)]]
  print('cached grouped Jacobian right inverse',len(u),time.perf_counter()-tt,flush=True)
  W=[]
  for k in range(7):
    f0=fixed_axis(k);X=[rational_mod(w,prime)for w in f0];Seq={(0,0):matrix[0],(1,0):X,(0,1):matrix[1]};F={k:mk(v)for k,v in Seq.items()};ob=None
    for b in pairs(order)[3:]:
       C0r=defaultdict(int)
       for i,FF in F.items():
          r0=sub(b,i)
          if r0 is None:continue
          for j,GG in F.items():
             r1=sub(r0,j)
             if r1 not in F:continue
             HH=F[r1]
             for g in range(n):
                for (a,x),(k0,y),(z,w) in product(FF[g][0],GG[g][1],HH[g][2]):C0r[(a*B+k0)*C+z]-=Sc0[g]*x*y*w
       s=[0]*NN;sol=inv*nmod_mat(len(r),1,[C0r.get(i,0)%prime for i in r],prime)
       for i,h in enumerate(u):s[h]=int(sol[i,0])
       J0=defaultdict(int)
       for i,w in enumerate(s):
          if w:
             for h,v in JJ[i]:J0[h]+=w*v
       if any((J0[i]-C0r[i])%prime for i in set(J0)|set(C0r)):ob=b;break
       Seq[b]=s;F[b]=mk(s)
    out=dict(axes=[C0['ids'][k],mover],first_obstacle=ob,formal_coeffs=len(Seq))
    if not ob:
       Z=approx(Seq,prime,order,7,9)
       if Z:
          D0,U0=Z;DP=ctx.from_dict({a:fmpq(str(w))for a,w in D0.items()});V0=[ctx.from_dict({a:fmpq(str(w))for a,w in V.items()})for V in U0]
          ok,g=exact(DP,V0);out.update(exact=ok,checked=g)
          if ok:
            out.update(denominator=[[a,b,str(w)]for (a,b),w in D0.items()],denominator_factors=[(str(V),int(r))for V,r in DP.factor()[1]],numerators=[[[a,b,str(w)]for (a,b),w in V.items()]for V in U0])
    W.append(out);print({a:b if a!='numerators'else len(b)for a,b in out.items()},time.perf_counter()-tt,flush=True)
    (p/f'F248-C411-GROUPED-A-MOVER-{mover}-JOINT-BIVARIATE-ATLAS.json').write_text(json.dumps(dict(records=W,source=J['source'],scope='Joint bivariate exact polynomial identity after denominators; one genuinely A-moving grouped tangent and one independent fixed-A tangent. No conclusion from individual formal continuation alone.'),separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])if len(sys.argv)>4 else 12)
