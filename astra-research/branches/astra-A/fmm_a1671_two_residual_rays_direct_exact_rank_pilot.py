"""Find strict lower bounds on the exact candidate rays, testing all holding axes."""
from pathlib import Path
import itertools as it,json,random,math
from flint import nmod_mat as Mat,fmpq as Q,fmpq_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1591_exceptional_infinity_character_pin import kshape
p=1009
def main():
 H=exact();rr=random.Random(63154380)
 D=json.loads(Path('FMM-A1670-ranktwo-patch-exact-fat-point-certificate.json').read_text())
 I=json.loads(Path('FMM-A1666-original-ranktwo-correction-locus-probe.json').read_text())[D['i']]
 h0,m=I['h'],I['m'];sh0=[8]*3;sh0[h0]=9
 R=[]
 for r0 in D['candidates']:
   r=list(map(Q,r0));k=next(j for j,u in enumerate(r)if u);sh=sh0[:];sh[m]-=1
   def project(j):
      if j!=k:return [(j-int(j>k),Q(1))]
      return [(i-int(i>k),-u/r[k])for i,u in enumerate(r)if i!=k and u]
   C={}
   for t,y in H.items():
      if any(j>=n for j,n in zip(t,sh0)):continue
      for i,u in project(t[m]):
         w=tuple(i if j==m else t[j]for j in range(3));C[w]=C.get(w,Q(0))+u*int(y)
   def mod(q):return int(q.numerator)*pow(int(q.denominator),-1,p)%p
   H0={t:mod(q)for t,q in C.items()if q}
   best=None;hits=[]
   for h in range(3):
     a,b=(h+1)%3,(h+2)%3;d=min(sh[a],sh[b]);z=2*(10-d)
     def mats(typ):
      return [typ([[C.get(tuple((k,i,j)[(h,a,b).index(t)]for t in range(3)),Q(0)) if typ==fmpq_mat
          else H0.get(tuple((k,i,j)[(h,a,b).index(t)]for t in range(3)),0) for j in range(sh[b])]for i in range(sh[a])])for k in range(sh[h])]
     typ=lambda *z:Mat(*z,p);M=mats(typ);maxr=0;cand=None
     for tr in range(250):
        P=[[int(i==j) if j<d else rr.randint(-3,3)for j in range(sh[a])]for i in range(d)]
        Q0=[[int(i==j) if i<d else rr.randint(-3,3)for j in range(d)]for i in range(sh[b])]
        f,u,v=[[rr.randint(-2,2)for _ in range(sh[h])]for _ in range(3)]
        def at(ty,M,u):
          return ty(P)*sum((a*m for a,m in zip(u,M)),ty(sh[a],sh[b]))*ty(Q0)
        N=at(typ,M,f)
        if not N.det():continue
        X,Y=[at(typ,M,w)*N.inv()for w in (u,v)];K=(X*Y-Y*X);r=K.rank();maxr=max(maxr,r)
        if r>z:
           Mq=mats(fmpq_mat);Nq=at(fmpq_mat,Mq,f)
           Xq,Yq=[at(fmpq_mat,Mq,w)*Nq.inv()for w in (u,v)];Kq=Xq*Yq-Yq*Xq
           assert Kq.rank()>=r
           cand=dict(held=h,shape=sh,P=P,Q=Q0,f=f,u=u,v=v,rank=Kq.rank(),det=str(Nq.det()));hits.append(cand);break
     print(r0,h,'n',d,'comm',maxr,'lim',z,'hit',bool(cand),flush=True)
     for n in range(3,sh[h]+1):
       for d0 in range(1,n-1):
         atom=math.comb(n-1,d0)
         if min(sh[a]*math.comb(n,d0),sh[b]*math.comb(n,d0+1))<=10*atom:continue
         U=[[rr.randint(-2,2)for _ in range(sh[h])]for _ in range(n)]if n<sh[h] else [[int(i==j)for j in range(n)]for i in range(n)]
         v=kshape(H0,h,U,d0,sh)
         if best is None or v*best['atom']>best['rank']*atom:best=dict(h=h,n=n,d=d0,rank=v,atom=atom,projection=U)
   print('best koszul',r0,best,flush=True)
   R.append(dict(ray=r0,comm=hits,koszul_best=best))
 with Path('FMM-A1671-two-residual-rays-direct-exact-rank-pilot.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
