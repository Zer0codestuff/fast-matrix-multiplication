"""Finite rank-nine candidates: exact coverage via order-eight defect-one transports."""
from pathlib import Path
import sympy as sp
import itertools as it,json,random,collections as co,sys
from flint import fmpq as Q,fmpq_mat as Mat,fmpq_mpoly_ctx
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1634_exact_double_L_two_pivot_transport import nu,ri
from fmm_a1682_rank9_exceptional_plane_saturated_recovery_pilot import eqsolve,read,fmt

def make(h,k):
 from fmm_a1684_finite_planes_order8_exact_transport import make as make0
 M,D=make0(h,k);S=[sp.Matrix(fmt(A)).applyfunc(sp.Rational)for A in M];f=None
 for i,j in it.combinations(range(6),2):
    for eps in (1,-1):
        if (S[i]+eps*S[j]).rank()==1:
            z=S[i]+eps*S[j];f=[int(k==i)+eps*int(k==j)for k in range(6)];break
    if f is not None:break
 assert f is not None
 c,zr=z.columnspace()[0],z.rowspace()[0]
 P=sp.Matrix.hstack(*c.T.nullspace()).T;Q0=sp.Matrix.hstack(*zr.nullspace())
 for W in ([P*M for M in S],[M*Q0 for M in S]):
    E=sp.Matrix.hstack(*sp.Matrix.hstack(*W).columnspace())
    R=sp.Matrix.hstack(*(r.T for r in sp.Matrix.vstack(*W).rowspace()))
    if E.cols!=7 or R.cols!=7:continue
    A=[R.gauss_jordan_solve(E.gauss_jordan_solve(Z)[0].T)[0].T for Z in W]
    return [read([[str(z)for z in row]for row in X.tolist()])for X in A],dict(D,reserved_form=f)
 raise RuntimeError('no order7 chart after rankone reservation')
def con(f,M,n):return sum((a*m for a,m in zip(f,M)),Mat(n,n))
def cut(A,I,J):return Mat([[A[i,j]for j in J]for i in I])
def cm(A,B):return A*B-B*A

def choices(S,u,v,rr):
 n=S[0].nrows();A,B=[con(z,S,n)for z in (u,v)];K=cm(A,B);cs=ri(K)
 if len(cs)!=2:return None
 rs=ri(K.transpose())
 # Grab two genuinely independent rows and columns selected from the chosen columns.
 rs=ri(cut(K,range(n),cs).transpose())
 C=fmpq_mpoly_ctx.get(tuple('x'+str(i)for i in range(len(S))));X=C.gens()
 def probe(A):
     D=[cm(A,M)for M in S];Uc=[cut(M,rs,cs)for M in D]
     V=[[sum(M[i,j]*x for M,x in zip(Uc,X))for j in range(2)]for i in range(2)]
     F=(V[0][0]*V[1][1]-V[0][1]*V[1][0]).factor()[1]
     if len(F)!=2 or any(a.total_degree()!=1 or t!=1 for a,t in F):return None
     forms=[[a.to_dict().get(tuple(int(i==j)for j in range(len(S))),Q(0))for i in range(len(S))]for a,_ in F]
     E=[];data=[]
     for j,l in enumerate(forms):
        V=[];W=[];samples=[];basis=nu(Mat([l]))
        for _ in range(10):
           cf=[rr.randint(-2,2)for _ in basis]
           v=[sum(a*b for a,b in zip(cf,t))for t in zip(*basis)]
           if not sum(a*b for a,b in zip(v,forms[1-j])):continue
           Q0=con(v,Uc,2)
           if Q0.rank()!=1:continue
           V+=nu(Q0.transpose());W+=nu(Q0)
           samples.append(list(map(str,v)))
           if len(samples)==3:break
        if not V:return None
        E.append((V,W));data.append(dict(form=list(map(str,l)),samples=samples))
     out=[]
     for k in range(2):
        a,b=nu(Mat(E[k][0])),nu(Mat(E[1-k][1]))
        if len(a)==len(b)==1:out.append((a[0],b[0]))
     K0=cut(K,rs,cs);CL=cut(K,range(n),cs)*K0.inv();RL=K0.inv()*cut(K,rs,range(n))
     return [([x[0]for x in (CL*Mat([[v]for v in a])).tolist()],(Mat([b])*RL).tolist()[0])for a,b in out],data
 U,V=probe(A),probe(B)
 if U is None or V is None:return None
 cert=[]
 for (a0,b0),(a1,b1) in it.product(U[0],V[0]):
    R0=Mat([a0,a1]).transpose()
    if R0.rank()!=2 or Mat([b0,b1]).rank()!=2:continue
    ix=ri(R0.transpose());D=cut(R0,ix,[0,1]).inv()*cut(K,ix,range(n))
    w0=Mat([D.tolist()[1]]);w1=Mat([[-x for x in D.tolist()[0]]])
    z0=Mat([[x]for x in a0]);z1=Mat([[x]for x in a1])
    if z1*w0-z0*w1!=K:continue
    if Mat(w0.tolist()+[b0]).rank()!=1 or Mat(w1.tolist()+[b1]).rank()!=1:continue
    fail=None
    for m,T in enumerate(S):
       rows=[];rhs=[]
       for P1,uu,vv in ((A,z0,w0),(B,z1,w1)):
          K1=cm(P1,T)
          for i,j in it.product(range(n),repeat=2):
             rows.append([Q(ii==i)*vv[0,j]for ii in range(n)]+[-Q(jj==j)*uu[i,0]for jj in range(n)])
             rhs.append(K1[i,j])
       Z=eqsolve(rows,rhs)
       if Z is None:fail=m;break
    if fail is None:return None
    cert.append(fail)
 return dict(u=u,v=v,rs=rs,cs=cs,det=str(cut(K,rs,cs).det()),certificates=[U[1],V[1]],fail=cert,counts=[len(U[0]),len(V[0])])
def main(h,k):
 M,D=make(h,k);rr=random.Random(6315186+100*h+k)
 R=[]
 for t in range(2,120):
   f=[t**i for i in range(6)];N=con(f,M,7);C=ri(N)
   n=7
   if len(C)<n:continue
   C=C[:n];L=ri(cut(N,range(n),C).transpose())
   hit=None
   for q in range(8):
      P0=[[int(j==k)if j in L else (rr.randint(-3,3)if q else 0)for j in range(n)]for k in L]
      Q0=[[int(j==k)if j in C else (rr.randint(-3,3)if q else 0)for k in C]for j in range(n)]
      P0=Mat(P0);Q0=Mat(Q0)
      G=P0*N*Q0
      if not G.det():continue
      S=[P0*M*Q0*G.inv()for M in M]
      for _ in range(15):
         u,v=[[rr.randint(-3,3)for _ in range(6)]for _ in range(2)]
         c=choices(S,u,v,rr)
         if c is not None:
            hit=dict(t=t,f=f,P=fmt(P0),Q=fmt(Q0),refdet=str(G.det()),**c)
            break
      if hit:break
   if hit:R.append(hit)
   if len(R)>=41:break
 print(h,k,D['sources'],'verified references',len(R),flush=True)
 with Path(f'FMM-A1691-rankone-reserved-char-pairs-order7-transport-{h}-{k}.json').open('x')as file:json.dump(dict(h=h,k=k,reserved_form=D['reserved_form'],references=R),file)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
