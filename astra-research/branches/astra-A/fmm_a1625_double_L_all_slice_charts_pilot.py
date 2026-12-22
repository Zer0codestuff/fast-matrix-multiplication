"""Double-L quotient: random order-8 charts plus all useful exterior-flattening shapes."""
from pathlib import Path
import itertools as it,json,random,math,collections as co
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1591_exceptional_infinity_character_pin import kshape
p=1009
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(631208901)
 assert all(v.q==1 for v in H.values())
 R=[]
 for J in it.combinations(range(3),2):
   sh=[9-int(h in J)for h in range(3)]
   Z={k:int(v)%p for k,v in H.items()if all(k[i]<sh[i]for i in range(3))}
   h0=sh.index(9)
   X=[]
   for h in range(3):
      a,b=(h+1)%3,(h+2)%3
      M=[nmod_mat([[Z.get(tuple((k,i,j)[(h,a,b).index(t)]for t in range(3)),0)for j in range(sh[b])]for i in range(sh[a])],p)for k in range(sh[h])]
      def con(f):return sum((v*m for v,m in zip(f,M)),nmod_mat(sh[a],sh[b],p))
      hist=co.Counter();hit=None
      for tr in range(400):
        f,u,v=[[rr.randint(-2,2)for _ in range(sh[h])]for _ in range(3)]
        A,B,C=[con(w)for w in (f,u,v)]
        P=[[int(i==j) for j in range(8)]+[rr.randint(-3,3)] for i in range(8)]if h!=h0 else None
        if a==h0:
           A,B,C=[nmod_mat(P,p)*W for W in (A,B,C)]
        if b==h0:
           A,B,C=[W*nmod_mat(P,p).transpose() for W in (A,B,C)]
        if not A.det():continue
        X1,X2=B*A.inv(),C*A.inv()
        K=X1*X2-X2*X1;r=K.rank();hist[r]+=1
        if r>6:
           hit=dict(projection=P,ref=f,u=u,v=v,order8_comm_rank=r,refdet=int(A.det()))
           break
      X.append(dict(held=h,hist=dict(hist),hit=hit));print(J,X[-1],flush=True)
   W=[];best=None
   for h in range(3):
      a,b=(h+1)%3,(h+2)%3
      for n in range(3,sh[h]+1):
       for d in range(1,n-1):
        atom=math.comb(n-1,d)
        if min(sh[a]*math.comb(n,d),sh[b]*math.comb(n,d+1))<=11*atom:continue
        hist=co.Counter()
        for tr in range(3 if n<sh[h] else 1):
         P=[[rr.randint(-2,2) for _ in range(sh[h])]for _ in range(n)]if n<sh[h] else [[int(i==j)for j in range(n)]for i in range(n)]
         v=kshape(Z,h,P,d,sh);hist[v]+=1
         rec=dict(h=h,n=n,d=d,rank=v,atom=atom,projection=P)
         if best is None or best['rank']*atom<best['atom']*v:best=rec
         if v>11*atom:W.append(rec);break
   R.append(dict(quotients=J,shape=sh,comm=X,best_koszul=best,certifying_koszul=W))
   print('best koszul',J,best,'certifying',len(W),flush=True)
 with Path('FMM-A1625-double-L-all-slice-charts-pilot.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
