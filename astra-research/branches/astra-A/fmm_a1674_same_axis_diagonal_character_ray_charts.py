"""Handle the reference-singular diagonal characters separately in the L,d quotient."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from flint import nmod_mat as Mat, fmpq as Q,fmpq_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1591_exceptional_infinity_character_pin import kshape
p=1009
def main():
 H=exact();rr=random.Random(63154380)
 D=json.loads(Path('FMM-A1620-ranktwo-ratio-arrangement-replay-result.json').read_text())
 R=[]
 for J in D:
   h=J['axis'];ax=[h,(h+1)%3,(h+2)%3]
   M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for k in range(8)]
   for j,r0 in enumerate(J['char_vectors']):
      r=sp.Matrix([r0]).applyfunc(sp.Rational)
      P=sp.Matrix.hstack(*r.nullspace()).T
      W=[sum((u*m for u,m in zip(w,M)),sp.zeros(9))for w in P.tolist()]
      def mod(a):return int(a.p)*pow(int(a.q),-1,p)%p
      Z=[Mat([[mod(a)for a in r]for r in m.tolist()],p)for m in W]
      Wq=[fmpq_mat([[Q(str(a))for a in r]for r in m.tolist()])for m in W]
      def at(f,M,matrix):return sum((a*m for a,m in zip(f,M)),matrix(9,9))
      hit=None;nmax=0
      for _ in range(120):
        f,u,v=[[rr.randint(-2,2)for _ in range(7)]for _ in range(3)]
        P0=[[int(i==j) if j<8 else rr.randint(-2,2) for j in range(9)]for i in range(8)]
        Q0=[[int(i==j) if i<8 else rr.randint(-2,2) for j in range(8)]for i in range(9)]
        typ=lambda *z:Mat(*z,p)
        L=typ(P0);Q1=typ(Q0)
        N=L*at(f,Z,typ)*Q1
        if not N.det():continue
        X,Y=[L*at(t,Z,typ)*Q1*N.inv()for t in (u,v)]
        r1=(X*Y-Y*X).rank();nmax=max(nmax,r1)
        if r1<=4:continue
        L=fmpq_mat(P0);Q1=fmpq_mat(Q0)
        Nq=L*at(f,Wq,fmpq_mat)*Q1
        Xq,Yq=[L*at(t,Wq,fmpq_mat)*Q1*Nq.inv()for t in (u,v)]
        rk=(Xq*Yq-Yq*Xq).rank();assert rk>=r1
        hit=dict(f=f,u=u,v=v,P=P0,Q=Q0,det=str(Nq.det()),rank=rk);break
      maxK=None
      if not hit:
         Ps={(i,j,k):mod(a)for i,Aq in enumerate(W)for j,k in it.product(range(9),repeat=2)if (a:=Aq[j,k])}
         for hd in range(3):
            shape=[7,9,9];a,b=(hd+1)%3,(hd+2)%3
            for n in range(3,shape[hd]+1):
              for d in range(1,n-1):
                atom=math.comb(n-1,d)
                if min(shape[a]*math.comb(n,d),shape[b]*math.comb(n,d+1))<=10*atom:continue
                U=[[rr.randint(-2,2)for _ in range(shape[hd])]for _ in range(n)]if n<shape[hd]else [[int(i==j)for j in range(n)]for i in range(n)]
                R0=kshape(Ps,hd,U,d,shape)
                if maxK is None or R0*maxK['atom']>maxK['rank']*atom:maxK=dict(hd=hd,n=n,d=d,rank=R0,atom=atom,projection=U)
      print(h,j,'comm',nmax,'Koszul',dict((k,v)for k,v in maxK.items()if k!='projection')if maxK else None,flush=True)
      R.append(dict(h=h,char=j,ray=r0,projection=[[str(v)for v in z]for z in P.tolist()],comm=hit,koszul=maxK))
 with Path('FMM-A1674-same-axis-diagonal-character-ray-charts.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
