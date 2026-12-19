"""Exact high-band cross-group dyad substitution with fixed normalized first-factor palette."""
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
from fractions import Fraction as F
from flint import fmpq_mat,fmpq
from sympy import Matrix
import sys,json,time
from F33_p7_pencil_atlas import source,C
from F35_p7_pencil_uneven_ab import native_axes
p=Path(__file__).parent;D=p.parent/'astra-D'
def cols(M,J):return fmpq_mat([[M[i,j]for j in J]for i in range(M.nrows())])if J else fmpq_mat(M.nrows(),0)
def rows(M,J):return cols(M.transpose(),J).transpose()
def ys(M):
   R,r=M.rref();return [next(j for j in range(R.ncols())if R[i,j])for i in range(r)]
def stack(A,B):return fmpq_mat([x+y for x,y in zip(A.tolist(),B.tolist(),strict=True)])
def null(M):
   N,r=M.rref();piv=[next(j for j in range(M.ncols())if N[i,j])for i in range(r)];J=[k for k in range(M.ncols())if k not in piv];U=fmpq_mat(M.ncols(),len(J))
   for h,j in enumerate(J):
     U[j,h]=1
     for i,z in enumerate(piv):U[z,h]=-N[i,j]
   return U

def rankfactor(M):
   P=ys(M);L=cols(M,P);r=len(P)
   if not r:return L,fmpq_mat(0,M.ncols())
   J=ys(L.transpose());R=rows(L,J).inv()*rows(M,J);assert L*R==M
   return L,R

def eligible_rays(AA,k):
   # AA[j] x = 0 encodes membership in receiver j on this factor side.
   if k==1:return [(fmpq_mat([[1]]),sum(1<<j for j,A in enumerate(AA)if not A.rank()))]
   assert k==2;V={}
   for j,A in enumerate(AA):
      B=null(A)
      if B.ncols()!=1:continue
      a,b=B.entries();V[(fmpq(1),b/a)if a else (fmpq(0),fmpq(1))]=None
   # Two generic rays realize the open cell and avoid the single annihilator of any opposite ray.
   h=0;n=0
   while n<2:
      x=(fmpq(1),fmpq(h));h+=1
      if x not in V:V[x]=None;n+=1
   R=[]
   for x in V:
     v=fmpq_mat([[i]for i in x]);R.append((v,sum(1<<j for j,A in enumerate(AA)if A*v==fmpq_mat(A.nrows(),1))))
   return R

def try_column(A,v):
 Q=stack(A,v);R,d=Q.rref();id=[]
 for i in range(d):
    j=next(j for j in range(Q.ncols())if R[i,j]);
    if j==A.ncols():return None
    id.append(j)
 return [(j,R[i,Q.ncols()-1])for i,j in enumerate(id)if R[i,Q.ncols()-1]]

def sha(M):return tuple(tuple(str(v)for v in z)for z in M.tolist())

def search(M,U,Pr,Fits,addone=False):
 r=len(M);P=[rankfactor(m)for m in M];k=[L.ncols()for L,R in P];annL=[null(L.transpose()).transpose()for L,R in P];annR=[null(R).transpose()for L,R in P];count=0
 best=None;base=0
 for pivot,(L,R) in enumerate(P):
   q=L.ncols();
   if not q:continue
   a=eligible_rays([W*L for W in (*annL,*Fits[0])],q);b=eligible_rays([W*R.transpose()for W in (*annR,*Fits[1])],q)
   target=cols(U,[pivot]);cache={}
   for (x,a0),(y,b0)in product(a,b):
      z=(y.transpose()*x)[0,0]
      if not z:continue
      fit=(a0>>r)&(b0>>r);m=(a0|b0)&fit&~(1<<pivot);K=[j for j in range(r)if m>>j&1]
      if m not in cache:cache[m]=try_column(cols(U,K),target)if K else None
      v=cache[m]
      use=[]
      if v:use.append([(K[j],c)for j,c in v]);
      if addone:
        for extra in range(r):
          if extra==pivot or not(fit>>extra&1) or (m>>extra&1)or k[extra]>=2:continue
          if Pr[extra][k[extra]+1]-Pr[extra][k[extra]]>=Pr[pivot][q]-Pr[pivot][q-1]:continue
          h=m|(1<<extra)
          H=sorted([*K,extra])
          if h not in cache:cache[h]=try_column(cols(U,H),target)
          v=cache[h]
          if v:use.append([(H[j],c)for j,c in v]);
      if not use:continue
      T=(L*x)*(y.transpose()*R)/z;J=M[pivot]-T;assert J.rank()==q-1
      for coeff in use:
        count+=1;res=[(g,M[g]+c*T)for g,c in coeff];
        vv=J.rank();r0=sum(Pr[g][V.rank()]-Pr[g][k[g]]for g,V in res)+Pr[pivot][vv]-Pr[pivot][q]
        if r0<base:
          base=r0;best=dict(pivot=pivot,negative=str(-1),receivers=[(i,str(c))for i,c in coeff],left=sha(L*x),right=sha(y.transpose()*R/z),saving=-r0,ranks=[(g,k[g],V.rank())for g,V in res]+[(pivot,k[pivot],vv)]),res+[(pivot,J)]
 return best,count

def actual(G,N,Q,W,r):
 G=C(Matrix(G).tolist());I=G.inv();X=cols(G,list(range(r)));Y=rows(I,list(range(r)));M=[]
 for i,j in Q:
   Z=fmpq_mat(4*r,r*2)
   for g in (i,j):
      B=(N[g][1]*X).entries();A=(Y*N[g][2]).entries();Z+=fmpq_mat([[W[g]*x*y for y in A]for x in B]);
   M.append(Z)
 return M

def replay(U,M,N):
 for h in range(U.nrows()):
   v=fmpq_mat(M[0].nrows(),M[0].ncols())
   for i in range(U.ncols()):
     if U[h,i]:v+=U[h,i]*(M[i]-N[i])
   assert v==fmpq_mat(v.nrows(),v.ncols())

def run(case,allf37,addone):
 t0=time.time();dim,f,N,Q,W,T=source();U=fmpq_mat([[N[i][0].entries()[a]/W[i]for i,j in Q]for a in range(8)]);J=json.loads((D/'audit_D67_p4_seed_joint_p2_p7_result.json').read_text());h=next(z['final']for z in J if tuple(z['orientation'])==case);r=case[2]%7;w=case[2]//7
 P=dict(zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)),map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True))
 axes=native_axes(h['gauges'],N,Q,h['partitions']);
 Ga,Gb=[C(Matrix(g).tolist())for g in h['gauges'][:2]];Ia,Ib=Ga.inv(),Gb.inv();aw,bw,_=h['partitions'];BL=[];CR=[]
 for (g,j),(a,b) in zip(Q,axes,strict=True):
   AH=Ia*N[g][0]*Gb;ac=max(aw[i]for i in range(2)if any(AH[i,k]for k in range(4)));bc=max(bw[i]for i in range(4)if any(AH[k,i]for k in range(2)));
   BR=[[Ib[t,j] if q==u else 0 for j,u in product(range(4),range(r))]for t,q in product(range(4),range(r))if b<min(bc,bw[t])];BL.append(fmpq_mat(BR)if BR else fmpq_mat(0,4*r));
   RR=[[Ga[j,t] if q==u else 0 for u,j in product(range(r),range(2))]for q,t in product(range(r),range(2))if a<min(ac,aw[t])];CR.append(fmpq_mat(RR)if RR else fmpq_mat(0,r*2));
 Pr=[[P[tuple(sorted((a,b,2*w+i)))]for i in range(4)]for a,b in axes]
 if allf37:
   B=json.loads((p/'F37-P7-PRICE-INDEPENDENT-CHANNEL-ATLAS-r5-step1.json').read_text());assert r==5;V=[[i,z['G']]for i,z in enumerate(B['profiles'])];V.sort(key=lambda t:sum(Pr[i][v]for i,v in enumerate(B['profiles'][t[0]]['profile'])))
   V=V[:allf37]
 else:V=[]
 I=[('D67',h['gauges'][2]),*V];Y=[]
 for ident,G in I:
   M=actual(G,N,Q,W,r);M0=M.copy();c=[a.rank()for a in M];old=sum(Pr[i][v]for i,v in enumerate(c));count=0;record=[]
   while True:
      Z,b=search(M,U,Pr,(BL,CR),addone);count+=b
      if Z is None:break
      cert,changes=Z;record.append(cert)
      for i,S in changes:M[i]=S
   final=sum(Pr[i][a.rank()]for i,a in enumerate(M));
   assert old-final==sum(t['saving']for t in record);replay(U,M,M0)
   z=dict(gauge=G,basis=ident,old=old,rank=final,raw_ranks=c,new_ranks=[V.rank()for V in M],trials=count,changes=record)
   if record:
      z['factorization']=[(sha(A),sha(B))for A,B in map(rankfactor,M)];
   Y.append(z);print('basis',ident,old,'→',final,len(record),count,time.time()-t0,flush=True)
 out=dict(shape=case,axis_cut=r,source=f,groups=Q,allow_one_receiver_increase=addone,axes=h['gauges'][:2],widths=h['partitions'],results=Y,seconds=time.time()-t0);(p/f'F40-CROSS-GROUP-CHANNEL-{case[0]}x{case[1]}x{case[2]}-f37{allf37}-add{addone}.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(tuple(map(int,sys.argv[1].split(','))),*map(int,sys.argv[2:]))
