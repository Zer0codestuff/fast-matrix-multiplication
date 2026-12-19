"""Try exact two-slice KCF lower bounds by enforcing zero/rank-one nilpotent-block connector."""
from pathlib import Path
from itertools import combinations,product
import argparse,json,random,numpy as np
from flint import nmod_mat,fmpz_mat,fmpq_mat
p=65521;rng=random.Random(517)
H=Path('fmm_Ballard_ten_full_koszul_envelope.py').read_text();exec(H[H.index('F,U=seed()'):H.index('O={}\nfor')].replace('F,U=seed()',"F,U=__import__('fmm_ballard_standard_cyclic_two_fixed').seed()"));
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--source',required=True);P.add_argument('--skip',required=True);P.add_argument('--support',type=int,default=3);P.add_argument('--tries',type=int,default=2);a=P.parse_args();J=json.loads(Path(a.source).read_text())['survivors'];skip={tuple(t) for t in json.loads(Path(a.skip).read_text())}
def rank(A):return nmod_mat((A%p).tolist(),p).rank()
def exact_null(A):
 R,n=A.nullspace()
 return fmpz_mat([[R[i,j] for j in range(n)] for i in range(A.ncols())])
def exact(T,av,tag):
 n,b,c=T.shape;A=fmpz_mat(np.einsum('i,ijk->jk',av,T).tolist());LA=exact_null(A.transpose()).transpose();RA=exact_null(A)
 mats=[fmpz_mat(T[j].tolist()) for j in range(n)];Z=[LA*M*RA for M in mats];nr,nc=LA.nrows(),RA.ncols();drop,side=tag
 c0=[(i,j) for i in range(nr) for j in range(nc) if side==0 or (side==1 and i!=drop) or (side==2 and j!=drop)];
 N=exact_null(fmpz_mat([[M[i,j] for M in Z] for i,j in c0])) if c0 else fmpz_mat([[int(i==j) for j in range(n)] for i in range(n)])
 for opt in range(10):
  if N.ncols()==0:return
  u=fmpz_mat([[rng.randint(-3,3) if opt else int(j==0)] for j in range(N.ncols())]);bv=N*u
  B=fmpz_mat([[sum(bv[k,0]*mats[k][i,j] for k in range(n)) for j in range(c)] for i in range(b)])
  mm=fmpz_mat([[A[i,j] for j in range(c)]+[B[i,j] for j in range(c)] for i in range(b)]).rank();nn=fmpz_mat([list(A[i,j] for j in range(c)) for i in range(b)]+[list(B[i,j] for j in range(c)) for i in range(b)]).rank();lo=mm+nn-A.rank()-(LA*B*RA).rank()
  if lo>=10:return dict(anchor0=[int(bv[j,0]) for j in range(n)],anchor1=av.tolist(),concise=[mm,nn],first_rank=A.rank(),connector_rank=(LA*B*RA).rank(),lower=lo)
O={}
for ix,z in enumerate(J):
 ids=z['ids'];r=z['goal']
 if tuple(ids) in skip:continue
 W=[term[ids,j,:].T for j in range(3)];R=[rref(V.T)[1] for V in W];W=[V[k,:] for V,k in zip(W,R)];done=False
 for m in range(3):
  X,Y,Z=[W[(m+j)%3] for j in range(3)];n,b,c=map(len,(X,Y,Z));T=np.einsum('ir,jr,kr->ijk',X,Y,Z)
  for ar in range(1,a.support+1):
   for ss in combinations(range(n),ar):
    for sg in product((1,-1),repeat=ar-1):
     av=np.zeros(n,dtype='int64');av[list(ss)]=(1,*sg);A=np.einsum('i,ijk->jk',av,T);r0=rank(A);want=b+c-r0-10
     if want<0:continue
     LA=null(A.T).T;RA=null(A);G=LA@T@RA%p;_,nr,nc=G.shape
     for side,drop in [(0,0)]+([(1,i) for i in range(nr)]+[(2,j) for j in range(nc)] if want>=1 else []):
      H=G if side==0 else np.delete(G,drop,axis=side)
      N=null(H.reshape(n,-1).T)
      if not N.shape[1]:continue
      for it in range(a.tries):
       bv=N[:,0] if it==0 else N@np.asarray([rng.randint(-2,2) for _ in range(N.shape[1])]);B=np.einsum('i,ijk->jk',bv%p,T)%p
       if (rank(np.hstack((A,B)))+rank(np.vstack((A,B)))-r0-rank(LA@B@RA))>=10:
        hit=exact(T,av,(drop,side))
        if hit:
         O[ix]=dict(ids=ids,mode=m,coordinates=R,**hit);Path(a.out).write_text(json.dumps(O,indent=2));print(ix,O[ix],flush=True);done=True;break
      if done:break
     if done:break
    if done:break
   if done:break
  if done:break
 print('finished',ix,done,flush=True)
Path(a.out).write_text(json.dumps(O,indent=2))
