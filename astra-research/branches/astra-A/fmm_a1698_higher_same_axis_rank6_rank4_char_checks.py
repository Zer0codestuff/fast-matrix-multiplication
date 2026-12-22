"""Finite diagonal-count and single residual family for the 5- and 6-space quotients."""
from pathlib import Path
import itertools as it,json,random,collections as co
import sympy as sp
from flint import fmpq as Q,fmpq_mat as Mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1634_exact_double_L_two_pivot_transport import ri
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def cv(A):return Mat([[Q(str(x))for x in r]for r in A.tolist()])
def can(A):
 M,c=A.rref();return M[:len(c),:]
def ks(X):return sp.Matrix.hstack(*X.nullspace()).T if X.nullspace()else sp.zeros(0,X.cols)
def main():
 H=exact();rr=random.Random(63154380)
 F=json.loads(Path('FMM-A1540-all-three-fixed-L-quotients-rank13-result.json').read_text())
 R=[]
 for J in F:
   h=J['axis'];ax=[h,(h+1)%3,(h+2)%3]
   A=[sp.Matrix(9,9,lambda i,j:H.get(tuple((idx,i,j)[ax.index(a)]for a in range(3)),0))for idx in range(8)]
   N=sum((a*m for a,m in zip(J['source']['reference'],A)),sp.zeros(9));B=sp.Matrix(J['flags_basis']).applyfunc(sp.Rational)
   Z=[B.inv()*M*N.inv()*B for M in A];P=set(map(tuple,J['support_offdiag']))
   C=[sp.Matrix([[a[i,i]for a in Z]])for i in range(9)]
   for s0,threshold,count in [(4,6,4),(5,4,6)]:
      cases={};families={}
      for I in it.combinations(range(9),count):
         T=can(sp.Matrix.vstack(*(C[i]for i in I)))
         if T.rows==s0:
            cases[tuple(T)]=T
         if T.rows<s0:
            assert s0==4 and T.rows==3
            families[tuple(T)]=T
      family=[]
      for W in families.values():
         s1=[i for i in range(9)if W.col_join(C[i]).rank()==W.rows];assert len(s1)==4
         T=sp.Matrix.hstack(*W.nullspace());assert T.cols==5
         P0={(a,b)for a,b in P if a not in s1 and b not in s1}
         G=[(a,b)for a,b in P0 if not any((a,k)in P0 and (k,b)in P0 for k in range(9))]
         L=[]
         for a,b in G:
            Z0=can(sp.Matrix.vstack(C[a],C[b],sp.Matrix([[m[a,b]for m in Z]]))*T)
            if Z0.rows==3:L.append(Z0)
         X=ks(sp.Matrix.vstack(*(ks(X0)for X0 in L)))if L else sp.eye(5)
         # Any additional character extends the plane to one of the finite cases already.
         family.append(dict(base=fmt(W),chars=s1,projection=fmt(T),constraining_covers=len(L),residual=fmt(X)))
         if X.rows==1:
           v=T.T.gauss_jordan_solve(X.T,freevar=True);V=v[0].subs({x:0 for x in v[1]})
           Y=can(W.col_join(V.T));cases[tuple(Y)]=Y
      allcases=[];hits=co.Counter()
      for W in cases.values():
         U=sp.Matrix.hstack(*W.nullspace()).T
         M=[sum((u*m for u,m in zip(v,A)),sp.zeros(9))for v in U.tolist()]
         # independent bound via one paired flattening, compensated by direct matrix samples if needed
         X=[cv(m)for m in M];d1=Mat([sum((a.tolist()[i]for a in X),[])for i in range(9)]).rank();d2=Mat(sum((m.tolist()for m in X),[])).rank()
         h0=dict(plane=fmt(W),quotient=fmt(U),dims=[d1,d2])
         if max(d1,d2)>=threshold:
            hits['flatten']+=1
         else:
            hit=None
            for _ in range(60):
               f,u,v=[[rr.randint(-2,2)for _ in M]for _ in range(3)]
               A0,U0,V0=[sum((a*m for a,m in zip(t,X)),Mat(9,9))for t in (f,u,v)]
               rc=ri(A0)
               if len(rc)>=threshold:
                  hit=dict(f=f,rank=len(rc));break
               n=len(rc)
               if n<1:continue
               rs=ri(Mat([[A0[i,j]for i in range(9)]for j in rc]))
               def cut(M):return Mat([[M[i,j]for j in rc]for i in rs])
               G=cut(A0);A1=cut(U0);B1=cut(V0)
               K=A1*G.inv()*B1-B1*G.inv()*A1
               if K.rank()>2*(threshold-1-n):
                  hit=dict(f=f,u=u,v=v,rs=rs,cs=rc,rank=K.rank(),n=n,det=str(G.det()));break
            if hit is None:print('SURVIVE',h,s0,fmt(W),d1,d2,flush=True)
            else:h0['hit']=hit
            hits['comm' if hit else 'unresolved']+=1
         allcases.append(h0)
      print(h,'Wdim',s0,'cases',len(cases),'families',[(d['chars'],d['constraining_covers'],len(d['residual']))for d in family],'hits',dict(hits),flush=True)
      R.append(dict(h=h,Wdim=s0,threshold=threshold,count=count,cases=allcases,families=family))
 with Path('FMM-A1698-higher-same-axis-rank6-rank4-char-checks.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
