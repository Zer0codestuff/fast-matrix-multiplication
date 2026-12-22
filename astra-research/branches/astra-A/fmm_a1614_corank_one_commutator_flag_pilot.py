"""Near-saturated commutator deficiencies: intersection of images at a common slice."""
from pathlib import Path
import itertools as it,json,random,collections as co
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1573_free_boundary_dyad_adjugate_pilot import piv
p=1009
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(74167531)
 out=[]
 for h in range(3):
  axes=[h,(h+1)%3,(h+2)%3]
  M=[nmod_mat([[int(H.get(tuple((k,i,j)[axes.index(a)]for a in range(3)),0))%p for j in range(9)]for i in range(9)],p)for k in range(9)]
  R=[]
  for t in range(7):
    line=([0]*8+[1])if t==1 else [rr.randrange(p)for _ in range(9)] if t else [0]*9
    f0=next((i for i,v in enumerate(line)if v),None)
    def vec():
        w=[rr.randrange(p)for _ in range(9)]
        if f0 is not None:w[f0]=(w[f0]-sum(a*b for a,b in zip(w,line))*pow(line[f0],-1,p))%p
        return w
    def con(f):return sum((a*m for a,m in zip(f,M)),nmod_mat(9,9,p))
    def null(M):
        D,r=M.nullspace()
        return [[int(D[j,i])for j in range(9)]for i in range(r)]
    W=[]
    for j in range(12):
      f=vec();N=con(f)
      if not N.det():continue
      G=N.inv();u=vec();A=con(u)*G
      X=[];Y=[];maxr=0;rs=[];Ys=[]
      for k in range(18):
         v=vec();B=con(v)*G;K=A*B-B*A;rk=K.rank();rs.append(rk)
         if rk!=7:continue
         maxr=max(maxr,rk)
         X+=null(K.transpose());Y+=null(K);Ys.append(v)
      if not X:continue
      rL=9-nmod_mat(X,p).rank();rR=9-nmod_mat(Y,p).rank()
      W.append(dict(f=f,u=u,vectors=Ys,intersection_L=rL,intersection_R=rR,ranks=rs))
    R.append(dict(h=h,t=t,line=line,tests=W))
    print(h,t,co.Counter((w['intersection_L'],w['intersection_R'])for w in W),co.Counter(r for w in W for r in w['ranks']),flush=True)
  out.append(R)
 with Path('FMM-A1614-corank-one-commutator-flag-pilot-result.json').open('x')as file:json.dump(out,file)
if __name__=='__main__':main()
