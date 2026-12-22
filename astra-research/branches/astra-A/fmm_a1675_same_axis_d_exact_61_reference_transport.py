"""Exact result from two saturated pivots at a normalized reference slice."""
from pathlib import Path
import itertools as it,json,random,math,sys,time
from flint import fmpq as Q,fmpq_mat as Mat,fmpq_mpoly_ctx
from fmm_a1673_double_same_axis_rank10_d_probe import make
from fmm_a1631_double_L_full_wedge_balanced_bidegree import det

def nu(A):
 R,r=A.rref();p=[next(j for j in range(R.ncols())if R[i,j])for i in range(r)]
 return [[(-R[p.index(i),j] if i in p else Q(i==j))for i in range(R.ncols())]for j in range(R.ncols())if j not in p]
def ri(A):
 R,r=A.rref()
 return [next(j for j in range(R.ncols())if R[i,j])for i in range(r)]
def fq(A):return [[str(v)for v in r]for r in A.tolist()]
def produce(h,k,stop):
 M,P0=make(h);z=7;n=9;k0=2
 C=fmpq_mpoly_ctx.get(tuple('x'+str(i)for i in range(z)));X=C.gens()
 a,b=(h+1)%3,(h+2)%3
 def con(f):return sum((a*m for a,m in zip(f,M)),Mat(n,n))
 rr=random.Random(63195465+h)
 R=[]
 for ft in range(k,k+stop*2+10):
   f=[ft**i for i in range(z)]
   N=con(f)
   if not N.det():continue
   G=N.inv();z0=[m*G for m in M]
   def at(v,Z,d=k0):return sum((a*m for a,m in zip(v,Z)),Mat(d,d))
   hit=None
   for tr in range(40):
     u,v=[[rr.randint(-3,3)for _ in range(z)]for _ in range(2)]
     A=con(u)*G;B=con(v)*G;K=A*B-B*A
     cs=ri(K)
     if len(cs)!=k0:continue
     rs=ri(Mat([[K[j,i]for j in range(n)]for i in cs]))
     def pri(W):return Mat([[W[i,j]for j in cs]for i in rs])
     def bind(A):return [pri(A*Q-Q*A)for Q in z0]
     bank=[u,v]
     ok=[]
     def part(Z):
       q=det([[sum(m[i,j]*v0 for m,v0 in zip(Z,X))for j in range(k0)]for i in range(k0)],C)
       D=q.factor()[1]
       if len(D)!=k0 or any(F.total_degree()!=1 or m!=1 for F,m in D):return None
       L=[]
       for F,m in D:
          dic=F.to_dict();L.append([dic.get(tuple(int(j==i)for j in range(z)),Q(0))for i in range(z)])
       facts=[]
       for l in L:
          ls=[[],[]];vs=[]
          basis=nu(Mat([l]))
          for _ in range(9):
            c=[rr.randint(-2,2)for i in basis]
            y=[sum(a*v for a,v in zip(c,j))for j in zip(*basis)]
            if sum(sum(a*b for a,b in zip(u,y))==0 for u in L)!=1:continue
            F0=at(y,Z)
            if F0.rank()!=k0-1:continue
            ls[0]+=nu(F0.transpose());ls[1]+=nu(F0);vs.append(list(map(str,y)))
            if len(vs)==4:break
          if not vs:return None
          facts.append(dict(form=list(map(str,l)),samples=vs,polars=ls))
       V=[]
       for S in it.combinations(range(k0),1):
           a=nu(Mat([z for j in S for z in facts[j]['polars'][0]]))
           b=nu(Mat([z for j in range(k0)if j not in S for z in facts[j]['polars'][1]]))
           if len(a)<1 or len(b)<1:continue
           V.append(dict(cut=S,E=a,F=b))
       for d0 in facts:del d0['polars']
       return V,facts
     S0=part(bind(A))
     if S0 is None:continue
     S1=part(bind(B))
     if S1 is None:continue
     Sv=[S0[0],S1[0]]
     if any(len(z['E'])!=1 or len(z['F'])!=1 for v0 in Sv for z in v0):continue
     def rk(a,b):return Mat(a+b).rank()
     checks=[(rk(J['E'],Q0['E']),rk(J['F'],Q0['F']))for J,Q0 in it.product(*Sv)]
     if any(s==t==k0 for s,t in checks):continue
     hit=dict(t=ft,f=f,refdet=str(N.det()),axes=list((h,a,b)),u=u,v=v,rs=rs,cs=cs,det6=str(pri(K).det()),certificates=[S0[1],S1[1]],
              ranks=checks,possibilities=[dict(cut=T['cut'],E=fq(Mat(T['E'])),F=fq(Mat(T['F'])))for R0 in Sv for T in R0],groups=list(map(len,Sv)),tries=tr+1)
     break
   print(h,ft,'cert' if hit else 'FAIL',hit and hit['groups'],hit and hit['ranks'],hit and hit['tries'],flush=True)
   if hit:R.append(hit)
   if len(R)>=stop:break
 with Path(f'FMM-A1675-same-axis-d-exact-transport-h{h}-start{k}-n{stop}.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':produce(*(int(s)for s in sys.argv[1:]))
