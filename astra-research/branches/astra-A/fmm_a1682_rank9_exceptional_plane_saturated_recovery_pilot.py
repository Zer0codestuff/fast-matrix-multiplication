"""Recover defect-one commuting extension from all pair identities at surviving planes."""
from pathlib import Path
import itertools as it,json,random,collections as co
import sympy as sp
from flint import fmpq as Q,fmpq_mat as Mat,fmpq_mpoly_ctx
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1631_double_L_full_wedge_balanced_bidegree import det
from fmm_a1634_exact_double_L_two_pivot_transport import nu,ri
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def read(A):return Mat([[Q(v)for v in r]for r in A])
def eqsolve(A,b):
 M=Mat([list(a)+[b0]for a,b0 in zip(A,b)]);Q0,r=M.rref()
 if any(not any(row[:-1]) and row[-1] for row in Q0.tolist()):return None
 nx=len(A[0]);y=[Q(0)]*nx
 for row in Q0.tolist()[:r]:
    i=next(i for i,v in enumerate(row)if v)
    y[i]=row[-1]
 return y
def main():
 H=exact();rr=random.Random(6324181)
 D=json.loads(Path('FMM-A1680-same-axis-rank9-exceptional-planes-pilot.json').read_text())
 C=fmpq_mpoly_ctx.get(tuple('x'+str(i)for i in range(6)));X=C.gens()
 O=[]
 for J in D:
   h=J['h'];ax=[h,(h+1)%3,(h+2)%3]
   N=[Mat([[int(H.get(tuple((idx,i,j)[ax.index(a)]for a in range(3)),0))for j in range(9)]for i in range(9)])for idx in range(8)]
   for k,D0 in enumerate(J['cases']):
     if D0['comm'] or D0['koszul']and D0['koszul']['rank']>9*D0['koszul']['atom']:continue
     W=read(D0['quotient'])
     M=[sum((a*m for a,m in zip(u,N)),Mat(9,9))for u in W.tolist()]
     def at(v,M,n=9):return sum((a*m for a,m in zip(v,M)),Mat(n,n))
     for _ in range(40):
       f=[rr.randint(-2,2)for _ in range(6)];N0=at(f,M);cs=ri(N0)
       if len(cs)>=8:break
     if len(cs)<8:
        print('skip order7',h,k,D0['sources'],flush=True);continue
     n=8;cs=cs[:n];rs=ri(Mat([[N0[i,j]for i in range(9)]for j in cs]))[:n]
     def cut0(M):return Mat([[M[i,j]for j in cs]for i in rs])
     M0=[cut0(M)for M in M];f0=f;S=[M*at(f,M0,n).inv()for M in M0]
     def cm(A,B):return A*B-B*A
     def cut(M,I,J):return Mat([[M[i,j]for j in J]for i in I])
     stages=co.Counter();hit=None
     for tr in range(35):
       u,v=[[rr.randint(-2,2)for _ in range(6)]for _ in range(2)]
       A,B=[at(t,S,n)for t in (u,v)];K=cm(A,B);cs1=ri(K)
       if len(cs1)!=2:continue
       rs1=ri(Mat([[K[i,j]for i in range(n)]for j in cs1]))
       # Extract full 8D candidate lines, not merely projected ones, from rank-one singular commutators.
       def probe(A):
          U=[cm(A,M)for M in S];Uc=[cut(M,rs1,cs1)for M in U]
          K0=[[sum(M[i,j]*x for M,x in zip(Uc,X))for j in range(2)]for i in range(2)]
          f=(K0[0][0]*K0[1][1]-K0[0][1]*K0[1][0]).factor()[1]
          if len(f)!=2 or any(a.total_degree()!=1 or n!=1 for a,n in f):return None
          forms=[[a.to_dict().get(tuple(int(i==j)for j in range(6)),Q(0))for i in range(6)]for a,_ in f]
          out=[]
          for i,w in enumerate(forms):
             E=[];F=[];c=nu(Mat([w]))
             for _ in range(6):
                a=[rr.randint(-2,2)for _ in c];u=[sum(a*v for a,v in zip(a,z))for z in zip(*c)]
                if not sum(a*b for a,b in zip(u,forms[1-i])):continue
                M0=at(u,U,n)
                if M0.rank()!=1:continue
                E+=nu(M0.transpose());F+=nu(M0)
             if not E:return None
             out.append((E,F))
          V=[]
          for j in range(2):
             a=nu(Mat(out[j][0]));b=nu(Mat(out[1-j][1]))
             if len(a)==len(b)==1:V.append((a[0],b[0]))
          return V
       P0,Q0=probe(A),probe(B)
       if P0 is None or Q0 is None:continue
       cases=[]
       for (a0,b0),(a1,b1) in it.product(P0,Q0):
          R0=Mat([a0,a1]).transpose()
          if R0.rank()!=2 or Mat([b0,b1]).rank()!=2:continue
          ix=ri(R0.transpose())
          V0=cut(R0,ix,[0,1]).inv()*cut(K,ix,range(n))
          v0=Mat([V0.tolist()[1]])
          v1=Mat([[-x for x in V0.tolist()[0]]])
          u0=Mat([[x]for x in a0]);u1=Mat([[x]for x in a1])
          if u1*v0-u0*v1!=K:continue
          if Mat(v0.tolist()+[b0]).rank()!=1 or Mat(v1.tolist()+[b1]).rank()!=1:continue
          def recover(Z):
             # Column variables c and row variables d in [A,Z] = c*v0 - u0*d and [B,Z] = c*v1-u1*d.
             rows=[];rhs=[]
             for P1,uu,vv in ((A,u0,v0),(B,u1,v1)):
                K1=cm(P1,Z)
                for i,j in it.product(range(n),repeat=2):
                   rows.append([Q(ii==i)*vv[0,j]for ii in range(n)]+[-Q(jj==j)*uu[i,0]for jj in range(n)])
                   rhs.append(K1[i,j])
             return eqsolve(rows,rhs)
          UV=[recover(Z)for Z in S]
          if any(v is None for v in UV):stages['linear-pair']+=1;continue
          vv=[Mat([v[n:]])for v in UV];uu=[Mat([[x]for x in v[:n]])for v in UV]
          T=list(it.combinations(range(6),2))
          if any(cm(S[i],S[j])!=uu[j]*vv[i]-uu[i]*vv[j]or (vv[i]*uu[j])[0,0]!=(vv[j]*uu[i])[0,0]for i,j in T):
             stages['other-pair']+=1;continue
          rows=[];rhs=[]
          for i,j in T:
             w=S[j]*uu[i]-S[i]*uu[j];z=vv[j]*S[i]-vv[i]*S[j]
             for kk in range(n):
                rows.append([-(a==i)*uu[j][kk,0]+(a==j)*uu[i][kk,0] for a in range(6)]);rhs.append(w[kk,0])
                rows.append([(a==i)*vv[j][0,kk]-(a==j)*vv[i][0,kk] for a in range(6)]);rhs.append(z[0,kk])
          Y=eqsolve(rows,rhs)
          if Y is None:stages['diagonal-block']+=1;continue
          cases.append(Y)
       stages['tested']+=1
       if not cases:
          hit=dict(f=f,u=u,v=v,rs=rs,cs=cs);break
     print(h,k,D0['sources'],'stages',dict(stages),'excluded for reference',bool(hit),flush=True)
     O.append(dict(h=h,k=k,sources=D0['sources'],stages=dict(stages),hit=hit))
 with Path('FMM-A1682-rank9-exceptional-plane-saturated-recovery-pilot.json').open('x')as file:json.dump(O,file)
if __name__=='__main__':main()
