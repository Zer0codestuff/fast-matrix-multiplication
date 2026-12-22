"""Finite exact charts and representative of exceptional one-parameter plane families."""
from pathlib import Path
import itertools as it,json,random,math
import sympy as sp
from flint import nmod_mat as Mat, fmpq as Q,fmpq_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1591_exceptional_infinity_character_pin import kshape
p=1009
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def canon(A):
 M,c=A.rref();return M[:len(c),:]
def main():
 H=exact();rr=random.Random(6326995)
 D=json.loads(Path('FMM-A1679-char-ray-second-direction-cover-arrangement.json').read_text())
 E=json.loads(Path('FMM-A1620-ranktwo-ratio-arrangement-replay-result.json').read_text())
 O=[]
 for J,Z in zip(D,E):
   h=J['h'];ax=[h,(h+1)%3,(h+2)%3]
   M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for k in range(8)]
   C=[sp.Matrix([u]).applyfunc(sp.Rational)for u in Z['char_vectors']]
   cases={};families=[]
   def push(U,source):
      U=canon(U)
      if U.rows!=2:return
      k=tuple(U);cases.setdefault(k,dict(plane=fmt(U),sources=[]))['sources'].append(source)
   for i,j in it.combinations(range(9),2):push(C[i].col_join(C[j]),['chars',i,j])
   push(sp.Matrix(J['unique_nochar_plane']).applyfunc(sp.Rational),['allcovers'])
   for d in J['char_cases']:
      i=d['char'];A=sp.Matrix(d['project']).applyfunc(sp.Rational)
      for S in d['exceptional']:
        T=sp.Matrix(S).applyfunc(sp.Rational)
        if T.rows==1:
           v=A.T.gauss_jordan_solve(T.T,freevar=True)
           Q0=v[0].subs({u:0 for u in v[1]})
           push(C[i].col_join(Q0.T),['exception',i])
        else:
           assert T.rows==2
           v=A.T.gauss_jordan_solve(T.T,freevar=True);Q0=v[0].subs({u:0 for u in v[1]})
           families.append(dict(char=i,basis=fmt(Q0.T),character=fmt(C[i])))
           for k,u in enumerate([Q0[:,0],Q0[:,1],Q0[:,0]+Q0[:,1],2*Q0[:,0]+3*Q0[:,1]]):
              push(C[i].col_join(u.T),['family',i,k])
   for c in cases.values():
      W=sp.Matrix(c['plane']).applyfunc(sp.Rational)
      P=sp.Matrix.hstack(*W.nullspace()).T
      W=[sum((u*m for u,m in zip(w,M)),sp.zeros(9))for w in P.tolist()]
      def mod(a):return int(a.p)*pow(int(a.q),-1,p)%p
      Z=[Mat([[mod(a)for a in r]for r in m.tolist()],p)for m in W]
      Wq=[fmpq_mat([[Q(str(a))for a in r]for r in m.tolist()])for m in W]
      def at(f,M,matrix):return sum((a*m for a,m in zip(f,M)),matrix(9,9))
      hit=None;nmax=0;sq=0
      for n in (9,8,7):
        bound=2*(9-n)
        for _ in range(25):
          f,u,v=[[rr.randint(-2,2)for _ in range(6)]for _ in range(3)]
          P0=[[int(i==j) if j<n else rr.randint(-2,2) for j in range(9)]for i in range(n)]
          Q0=[[int(i==j) if i<n else rr.randint(-2,2) for j in range(n)]for i in range(9)]
          typ=lambda *z:Mat(*z,p)
          L=typ(P0);Q1=typ(Q0)
          N=L*at(f,Z,typ)*Q1
          if not N.det():continue
          G=N.inv();X,Y=[L*at(t,Z,typ)*Q1*G for t in (u,v)]
          sq=max(sq,n)
          r1=(X*Y-Y*X).rank();nmax=max(nmax,r1)
          if r1<=bound:continue
          L=fmpq_mat(P0);Q1=fmpq_mat(Q0)
          Nq=L*at(f,Wq,fmpq_mat)*Q1
          Xq,Yq=[L*at(t,Wq,fmpq_mat)*Q1*Nq.inv()for t in (u,v)]
          rk=(Xq*Yq-Yq*Xq).rank();assert rk>=r1
          hit=dict(f=f,u=u,v=v,P=P0,Q=Q0,det=str(Nq.det()),rank=rk,order=n);break
        if hit:break
      maxK=None
      if not hit:
         Ps={(i,j,k):mod(a)for i,Aq in enumerate(W)for j,k in it.product(range(9),repeat=2)if (a:=Aq[j,k])}
         for hd in range(3):
            shape=[6,9,9];a,b=(hd+1)%3,(hd+2)%3
            for n in range(3,shape[hd]+1):
              for d in range(1,n-1):
                atom=math.comb(n-1,d)
                if min(shape[a]*math.comb(n,d),shape[b]*math.comb(n,d+1))<=9*atom:continue
                U=[[rr.randint(-2,2)for _ in range(shape[hd])]for _ in range(n)]if n<shape[hd]else [[int(i==j)for j in range(n)]for i in range(n)]
                R0=kshape(Ps,hd,U,d,shape)
                if maxK is None or R0*maxK['atom']>maxK['rank']*atom:maxK=dict(hd=hd,n=n,d=d,rank=R0,atom=atom,projection=U)
      if not hit and (maxK is None or maxK['rank']<=9*maxK['atom']):print('SURVIVE',h,c['sources'],sq,nmax,maxK and (maxK['rank'],maxK['atom']),flush=True)
      c.update(quotient=fmt(P),comm=hit,koszul=maxK)
   print('TOTAL',h,len(cases),'comm',sum(c['comm'] is not None for c in cases.values()),'Koszul',sum(bool(c['koszul']and c['koszul']['rank']>9*c['koszul']['atom'])for c in cases.values()),flush=True)
   O.append(dict(h=h,cases=list(cases.values()),families=families))
 with Path('FMM-A1680-same-axis-rank9-exceptional-planes-pilot.json').open('x')as file:json.dump(O,file)
if __name__=='__main__':main()
