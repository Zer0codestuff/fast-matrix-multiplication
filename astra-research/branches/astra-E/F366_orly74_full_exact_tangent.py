"""Orly 2x6x8, full normalized derivative after rationally eliminating B."""
from collections import Counter, defaultdict
from functools import cached_property
from itertools import product,combinations_with_replacement
from flint import nmod_mat,fmpq_mat,fmpq
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols as qcols,rows as qrows
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F193_nine_column_exact_tangent_lift import rr
from F175_r45_independent_receiver_atlas import p
import time,sys,json

def rows(M,ix):return nmod_mat(len(ix),M.ncols(),[M[i,j]for i in ix for j in range(M.ncols())],M.modulus())
def cols(M,ix):return nmod_mat(M.nrows(),len(ix),[M[i,j]for i in range(M.nrows())for j in ix],M.modulus())
def show(L):return [[i,str(w)]for i,w in enumerate(L)if w]
def load_sparse(L,n,f=fmpq):
   V=[f(0)]*n
   for i,w in L:V[i]=f(w)
   return V

class Chart:
 def __init__(self,src,pr):
  self.pr=pr;self.src=src;self.q,T=get(src);self.T=T
  self.A,self.B,self.C=[fmpq_mat([U[j]for U in T])for j in range(3)]
  self.n=len(T);self.a,self.b,self.c=[X.ncols()for X in [self.A,self.B,self.C]];self.ac=self.a*self.c
  self.lock=[[next(i for i,w in enumerate(V)if w)for V in X.tolist()]for X in [self.A,self.C]]
  self.vars=[(t,j,i)for t in range(self.n)for j,k in ((0,self.a),(2,self.c))for i in range(k)if i!=self.lock[j//2][t]]
  self.d=len(self.vars)
  self.Am,self.Bm,self.Cm=[self.mod(X)for X in [self.A,self.B,self.C]]
  self.P=self.dyad(self.Am,self.Cm);self.I=pv(self.P.transpose());assert len(self.I)==self.n
  self.J=sorted(set(range(self.ac))-set(self.I))
  self.PJ=rows(self.P,self.J);self.PI=rows(self.P,self.I).inv()
  G=nmod_mat(self.ac,self.d,pr)
  for s,(t,j,i) in enumerate(self.vars):
    if j==0:
       for k in range(self.c):G[i*self.c+k,s]=self.Cm[t,k]
    else:
       for k in range(self.a):G[k*self.c+i,s]=self.Am[t,k]
  E=self.proj(G);self.h=len(self.J)*self.b
  self.D=nmod_mat(self.h,self.d,pr)
  for s,(t,j,i) in enumerate(self.vars):
      for l in range(len(self.J)):
         x=E[l,s]
         if x:
            for k in range(self.b):
               if y:=self.Bm[t,k]:self.D[l*self.b+k,s]=x*y
 def mod(self,M):return nmod_mat(M.nrows(),M.ncols(),[rational_mod(w,self.pr)for w in M.entries()],self.pr)
 def dyad(self,A,C):
  L=[A[t,i]*C[t,j]for i,j in product(range(self.a),range(self.c))for t in range(self.n)]
  return nmod_mat(self.ac,self.n,L,self.pr)if isinstance(A,nmod_mat)else fmpq_mat(self.ac,self.n,L)
 def proj(self,X):return rows(X,self.J)-self.PJ*(self.PI*rows(X,self.I))
 def vec(self,X):return nmod_mat(self.h,1,self.proj(X).entries(),self.pr)
 @cached_property
 def Pq(self):return self.dyad(self.A,self.C)
 @cached_property
 def QI(self):return qrows(self.Pq,self.I).inv()
 def Coeff(self,x):
  f=(lambda a,b:nmod_mat(a,b,self.pr))if isinstance(x[0],(int,type(self.Am[0,0])))else fmpq_mat
  U,V=f(self.n,self.a),f(self.n,self.c)
  for (t,j,i),w in zip(self.vars,x,strict=True):
      if w:(U if j==0 else V)[t,i]=w
  return U,V
 def MD(self,U,V):return self.dyad(U,self.Cm)+self.dyad(self.Am,V)
 def QD(self,U,V):return self.dyad(U,self.C)+self.dyad(self.A,V)
 def normalize(self,U,V):
   Z=[U,V];L=[]
   for t,j,i in self.vars:
     I=j//2;X,Y=[self.A,self.C][I],Z[I];k=self.lock[I][t]
     L.append(Y[t,i]-Y[t,k]*X[t,i]/X[t,k])
   return L
 def physical_gl(self):
   G=[]
   for j,d in enumerate(self.q):
      for u,v in product(range(d),repeat=2):
          Y=[fmpq_mat(self.n,X.ncols())for X in [self.A,self.B,self.C]]
          for h in range(self.n):
             k=(j-1)%3;d1=self.q[(j+1)%3]
             for l in range(d1):Y[j][h,u*d1+l]=[self.A,self.B,self.C][j][h,v*d1+l]
             for l in range(self.q[k]):Y[k][h,l*d+v]=-[self.A,self.B,self.C][k][h,l*d+u]
          G.append(self.normalize(Y[0],Y[2]))
   return G
 def fixed(self,path,old_rot):
   x=json.loads((p/path).read_text());q,T=get(x['stock']);assert x['fixed']==2
   pm=[next(i for i,w in enumerate(Z[0])if w)for Z in T]
   ids=[(t,j,i)for t in range(self.n)for j in (0,1)for i in range(len(T[t][j]))if j or i!=pm[t]]
   assert len(ids)==x['variables'] and q==self.q[old_rot:]+self.q[:old_rot]
   scale=[]
   for t in range(self.n):
       z=[]
       for j in range(3):
          U,V=T[t][j],self.T[t][(j+old_rot)%3]
          k0=next(i for i,w in enumerate(U)if w)
          z.append(V[k0]/U[k0])
          assert [z[-1]*w for w in U]==V
       assert z[0]*z[1]*z[2]==1
       scale.append(z)
   O=[]
   for H in x['exact_tangent']:
      W=[fmpq_mat(self.n,Y.ncols())for Y in [self.A,self.B,self.C]]
      for v,w in H:
         t,j,i=ids[v]
         W[(j+old_rot)%3][t,i]=fmpq(w)*scale[t][j]
      O.append(self.normalize(W[0],W[2]))
   return O

def run(src,pr):
 t0=time.perf_counter();Q=Chart(src,pr);print('full reduced derivative',Q.h,Q.d,time.perf_counter()-t0,flush=True)
 M,d=Q.D.nullspace();print('modular nullity',d,time.perf_counter()-t0,flush=True)
 # Exact lower rank from mod; verify complementary exact rational tangent columns.
 Z=[];counts=0;PM=qrows(Q.Pq,Q.J);I0=Q.QI
 for k in range(d):
    x=[fmpq(str(rr(int(M[i,k]),pr))) if M[i,k]else fmpq(0) for i in range(Q.d)]
    U,V=Q.Coeff(x)
    E=Q.QD(U,V)*Q.B;Y=-I0*qrows(E,Q.I)
    assert Q.Pq*Y+E==fmpq_mat(Q.ac,Q.b),(k,show(x))
    Z.append(x);counts+=Q.ac*Q.b
 print('exact full tangent',d,counts,time.perf_counter()-t0,flush=True)
 r=Q.d-d
 g=Q.physical_gl();G=nmod_mat([[(rational_mod(w,pr))for w in v]for v in g],pr).transpose();I=pv(G)
 for i in I:assert not any((Q.D*cols(G,[i])).entries())
 # The GL action has central 2D kernel in normalized coordinates. A full
 # (sum of squared sizes - 2) modular minor then certifies exact gauge dim.
 assert fmpq_mat(g).rank()==len(I)
 gd=len(I);M=cols(M,list(range(d)))
 Gt=nmod_mat(Q.d,G.ncols()+M.ncols(),[w for a,b in zip(G.tolist(),M.tolist(),strict=True)for w in a+b],pr)
 J=pv(Gt);extra=[i-G.ncols()for i in J if i>=G.ncols()];assert len(J)==d
 J0=pv(Q.D);D0=cols(Q.D,J0);I0=pv(D0.transpose());assert len(J0)==len(I0)==r
 out=dict(source=src,shape=Q.q,modulus=pr,variables=Q.vars,pivot_dyad_rows=Q.I,pivot_derivative_rows=I0,pivot_derivative_cols=J0,exact_full_tangent_dim=d,exact_lift_entries=counts,physical_gauge_dim=gd,gauge_extra_tangent_ids=extra,tangent=[show(v)for v in Z])
 dest=p/f'F366-ORLY74-FULL-NORMALIZED-EXACT-TANGENT-p{pr}.json'
 dest.write_text(json.dumps(out,separators=(',',':'))+'\n')
 print('exact gauges',gd,'extra',extra,time.perf_counter()-t0,flush=True)
 for stem,rot in [('F331-ORLY74-FIXED-LEG-TANGENT-2-p65521.json',0),('F359-ORLY74-CYCLIC-FIXED-LEG-TANGENT-2-p65521.json',1)]:
    try:H=Q.fixed(stem,rot)
    except AssertionError:print('different term normalization',stem,flush=True);continue
    V=nmod_mat([[rational_mod(w,pr)for w in v]for v in H],pr).transpose()
    assert not any((Q.D*V).entries())
    Gt=nmod_mat(Q.d,G.ncols()+V.ncols(),[w for a,b in zip(G.tolist(),V.tolist(),strict=True)for w in a+b],pr)
    J=pv(Gt);ids=[i-G.ncols()for i in J if i>=G.ncols()]
    print('fixed',stem,'transverse',ids,flush=True)
    out.setdefault('fixed_extra',[]).append(dict(source=stem,rotation=rot,tangent_ids=ids,tangents=[show(H[j])for j in ids]))
 out['seconds']=time.perf_counter()-t0;dest.write_text(json.dumps(out,separators=(',',':'))+'\n');print('done',time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
