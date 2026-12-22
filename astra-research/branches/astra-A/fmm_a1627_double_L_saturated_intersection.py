"""Rank=n+k, one fixed x: both saturated commutator intersections have dim>=k."""
from pathlib import Path
import itertools as it,json,random,collections as co
from flint import nmod_mat,fmpq_mat
from fmm_a1527_exact_completion_coordinates import exact
p=1009
Z=None
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(63190583)
 R=[]
 for J in it.combinations(range(3),2):
   sh=[9-int(h in J)for h in range(3)]
   h0=sh.index(9)
   X=[]
   for h in range(3):
      a,b=(h+1)%3,(h+2)%3
      M0=[[[int(H.get(tuple((k,i,j)[(h,a,b).index(t)]for t in range(3)),0))for j in range(sh[b])]for i in range(sh[a])]for k in range(sh[h])]
      def mats(typ):
         return [typ(z)for z in M0]
      def sat(typ,M,f,P):
         N=sum((z*m for z,m in zip(f,M)),typ(sh[a],sh[b]))
         if a==h0:return typ(P)*N
         if b==h0:return N*typ(P).transpose()
         return N
      typ=lambda *z:nmod_mat(*z,p);M=mats(typ)
      hist=co.Counter();hit=None
      for tr in range(160):
        f,u=[[rr.randint(-2,2)for _ in range(sh[h])]for _ in range(2)]
        P=[[int(i==j) for j in range(8)]+[rr.randint(-3,3)] for i in range(8)]if h!=h0 else None
        N=sat(typ,M,f,P)
        if not N.det():continue
        G=N.inv();A=sat(typ,M,u,P)*G
        l=[];r=[];vs=[]
        for _ in range(16):
           v=[rr.randint(-2,2)for _ in range(sh[h])]
           B=sat(typ,M,v,P)*G;K=A*B-B*A
           if K.rank()!=6:continue
           for W,W0 in ((l,K.transpose()),(r,K)):
               E,n=W0.nullspace();assert n==2
               W.extend([[int(E[i,j])for i in range(8)]for j in range(n)])
           vs.append(v)
        if not vs:continue
        stats=tuple(8-nmod_mat(q,p).rank()for q in (l,r))
        hist[stats]+=1
        if min(stats)>=3:continue
        Mq=mats(fmpq_mat);Nq=sat(fmpq_mat,Mq,f,P);Gq=Nq.inv();Aq=sat(fmpq_mat,Mq,u,P)*Gq
        Y=[]
        for v in vs:
           B=sat(fmpq_mat,Mq,v,P)*Gq;K=Aq*B-B*Aq;assert K.rank()==6
           Y.append(K)
        side=stats.index(min(stats))
        if side:Y=[A.transpose()for A in Y]
        Q=fmpq_mat([[
           sum((Y[0][i%8,j%8] if j//8==0 else -Y[j//8][i%8,j%8] if j//8==i//8+1 else 0 for _ in [0]))
           for j in range(8*len(Y))]for i in range(8*(len(Y)-1))])
        r0=Q.rank();x=6*len(Y)-r0;assert x==stats[side]
        hit=dict(projection=P,ref=f,u=u,ys=vs,side=['image','row'][side],intersection=x,blockrank=r0,refdet=str(Nq.det()))
        break
      X.append(dict(held=h,hist=[[list(k),v]for k,v in sorted(hist.items())],hit=hit));print(J,X[-1],flush=True)
   R.append(dict(quotients=J,shape=sh,results=X))
 with Path('FMM-A1627-double-L-saturated-intersection.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
