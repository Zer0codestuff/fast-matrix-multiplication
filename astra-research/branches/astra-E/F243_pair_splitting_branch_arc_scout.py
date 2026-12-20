"""Reconstruct genuinely A-moving rational curves while preserving the original 27 projective A pairs."""
from collections import defaultdict,Counter
from itertools import product
from pathlib import Path
from fractions import Fraction
from array import array
import json,time,sys
from flint import nmod_mat,fmpq_poly,fmpq
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F193_nine_column_exact_tangent_lift import jac_columns
from F207_reconstruct_exact_nonlinear_rank63_curves import try_reconstruct,rational_mod,rows0,cols0,pv
from F175_r45_independent_receiver_atlas import p
from F196_groupwise_row_column_exact_lines import sol
from F40_cross_group_rank_substitution import null
from flint import fmpq_mat
from five_cut_transport import ROOT

def prepare(lift,prime):
  J=json.loads(Path(lift).read_text());q,S=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source']);T=unpack(q,S)
  d=[q[k]*q[(k+1)%3]for k in range(3)];A,B,C=d;n0=sum(d);n=len(T);off=B+C
  Sc=[fmpq(1)]*n;Groups=[[i]for i in range(n)];ig={i:i for i in range(n)};size=A*n;N=size+n*off
  base=[u for W in T for u in W[0].entries()]+[w for U in T for A0 in U[1:]for w in A0.entries()]
  v,J0=jac_columns(q,T)
  JC=[J0[i*n0+b] for i in range(n) for b in range(A)]+[J0[i*n0+A+k]for i in range(n)for k in range(off)]
  assert len(JC)==N
  K=json.loads((p/'F239-C411-STRUCTURAL-BINARY-TANGENT-QUADRICS-cap1.json').read_text())
  W=[tuple(tuple(y)for y in x)for v in K['edges'] for x in v['factors']]
  L=((263,'1'),(265,'-1'));P=sorted(set(W)-{L})
  N0=len(J['tangent']);U=fmpq_mat([[fmpq(dict(z).get(i,'0'))for i in range(N0)]for z in [L,*P]])
  assert U.rank()==30
  X=fmpq_mat([[1]]+[[0]]*len(P));a=sol(U,X);assert a is not None
  Ns=null(U);cols0=[[Ns[j,i]for j in range(N0)]for i in range(Ns.ncols())]
  # Test the simplest affine solution of all structural quadratic branches,
  # then a few sparse independent moves within the companion kernel.
  Q=[list(a.entries())]
  for x in sorted(cols0,key=lambda a:sum(bool(w)for w in a))[:8]:
      Q.append([u+v for u,v in zip(a.entries(),x,strict=True)])
  def direction(i):
     J0={}
     for k,w in enumerate(Q[i]):
        if not w:continue
        for g,v0 in J['tangent'][k]:J0[g]=J0.get(g,fmpq(0))+w*fmpq(v0)
     return [J0.get(i*n0+k,0)for i in range(n)for k in range(A)]+[J0.get(i*n0+A+k,0)for i in range(n)for k in range(off)]
  return J,q,T,d,Groups,ig,Sc,base,direction,v,JC,size

def run(lift,prime,order):
  tt=time.perf_counter();J,q,T,d,G,ig,Sc,base,H,V,JC,size=prepare(lift,prime);A,B,C=d;n=len(T);off=B+C;NN=len(JC)
  right=p/'F243-C411-FULL-A-RIGHT-INVERSE-65521.bin';jp=right.with_suffix('.json')
  JJ=[[(i,rational_mod(x,prime))for i,x in U if rational_mod(x,prime)]for U in JC]
  if right.exists() and jp.exists():
     D=json.loads(jp.read_text());u=D['cols'];r=D['rows'];D0=array('H'if prime<65536 else 'I')
     with right.open('rb') as f:D0.fromfile(f,len(u)**2)
     inv=nmod_mat(len(u),len(u),D0.tolist(),prime);del D0
  else:
     L=nmod_mat(V,NN,prime)
     for j,U in enumerate(JJ):
        for i,w in U:L[i,j]=w
     u=pv(L);V0=cols0(L,u,prime);r=pv(V0.transpose());assert len(u)==len(r)==NN-287,(len(u),NN)
     inv=rows0(V0,r,prime).inv();del L,V0
     with right.open('wb')as f:
        for i in range(len(u)):array('H'if prime<65536 else 'I',[int(inv[i,j])for j in range(len(u))]).tofile(f)
     jp.write_text(json.dumps(dict(cols=u,rows=r,prime=prime,source=J['source']),separators=(',',':'))+'\n')
  print('grouped right inverse',len(u),'domain',NN,'sec',time.perf_counter()-tt,flush=True)
  Sc0=[rational_mod(w,prime)for w in Sc]
  def mk(U,integer=True):
     S0=lambda a:[(i,x)for i,x in enumerate(a)if x]
     return [(S0(U[ig[g]*A:(ig[g]+1)*A]),S0(U[size+g*off:size+g*off+B]),S0(U[size+g*off+B:size+(g+1)*off])) for g in range(n)]
  def exact(D,U):
     R=defaultdict(fmpq_poly)
     L=mk(U)
     for g,(X,Y,Z) in enumerate(L):
        for (i,u),(j,v),(k,w) in product(X,Y,Z):R[(i*B+j)*C+k]+=Sc[g]*u*v*w
     goal={((i*q[1]+j)*B+j*q[2]+k)*C+k*q[0]+i:D*D*D for i,j,k in product(*map(range,q))}
     return {k:w for k,w in R.items()if w}==goal,len(R)
  R=[];V0=[rational_mod(x,prime)for x in base];f0=mk(V0)
  for j in range(9):
     v1=H(j);S=[V0,[rational_mod(w,prime)for w in v1]];F=[f0,mk(S[1])];ob=None
     for k in range(2,order+1):
        W=defaultdict(int)
        for i in range(k):
         for j0 in range(k-i+1):
          h=k-i-j0
          if j0>=k or h>=k:continue
          for g in range(n):
             for (a,x),(b,y),(c,z) in product(F[i][g][0],F[j0][g][1],F[h][g][2]):W[(a*B+b)*C+c]-=Sc0[g]*x*y*z
        z=[0]*NN;sol=inv*nmod_mat(len(r),1,[W.get(i,0)%prime for i in r],prime)
        for i,h in enumerate(u):z[h]=int(sol[i,0])
        N0=defaultdict(int)
        for i,w in enumerate(z):
           if w:
              for h,a in JJ[i]:N0[h]+=w*a
        if any((N0[h]-W[h])%prime for h in set(N0)|set(W)):ob=k;break
        S.append(z);F.append(mk(z))
     out=dict(tangent_id=j,formal_order=len(S)-1,first_failure=ob)
     if not ob:
        Z=try_reconstruct(S,prime,8,7)
        if Z:
           D,Ps=Z;a0,c0=exact(D,Ps);out.update(exact_curve=a0,checked_coeffs=c0)
           if a0:
              assert [p[1]-D[1]*p[0]for p in Ps]==v1
              out.update(denominator=[str(w)for w in D.coeffs()],numerators=[[[i,str(w)]for i,w in enumerate(x.coeffs())if w]for x in Ps])
     R.append(out);print({a:b if a!='numerators'else len(b)for a,b in out.items()},time.perf_counter()-tt,flush=True)
     (p/'F243-C411-PAIR-SPLITTING-BRANCH-EXACT-ARC-SCOUT.json').write_text(json.dumps(dict(records=R,source=J['source'],group_count=len(G),prime=prime,tangent_dimension=NN-len(u),scope='Full factor equations; sample exact normalised directions on the narrow structural quadratic cone branch, with nonzero projective A-pair splitting. Finite probing, not a classification of arcs.'),separators=(',',':'))+chr(10))
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521,int(sys.argv[3])if len(sys.argv)>3 else 14)
