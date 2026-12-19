"""Exact rational selection of a rank-one transfer with an exceptional extra receiver drop."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
from fractions import Fraction as F
from flint import fmpq_mat,fmpq
from sympy import Matrix
import sys,json,time
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,try_column,replay,actual,sha,ys
from F33_p7_pencil_atlas import source,C
from F35_p7_pencil_uneven_ab import native_axes
from F68_block_channel_transfer_scout import stack0
p=Path(__file__).parent;D=p.parent/'astra-D'
def E(n):return fmpq_mat([[int(i==j) for j in range(n)]for i in range(n)])
def zero(A):return not any(A.entries())

def solve(H,K):
 no=H.ncols();eye=E(no);b=fmpq_mat([[1],[-1]])
 for L in [(i,)for i in range(no)]+list(combinations(range(no),2)):
    x=cols(eye,[L[0]]);x=x+cols(eye,[L[1]]) if len(L)==2 else x
    u,v=H*x,K*x;A=fmpq_mat([u.entries(),v.entries()]);J=ys(A)
    if len(J)<2:continue
    y=fmpq_mat(H.nrows(),1);g=cols(A,J).inv()*b
    for k,j in enumerate(J):y[j,0]=g[k,0]
    return x,y
 V=null(H+K)
 for i in range(V.ncols()):
    x=cols(V,[i]);u=H*x
    if zero(u):continue
    j=next(a for a,r in enumerate(u.entries())if r);v=fmpq_mat(H.nrows(),1);v[j,0]=1/u[j,0];return x,v
 return None

def chart(case):
 q,f,N,Q,W,_=source();r=5;w=11 if case==(46,92,82) else 1
 if case==(46,92,82):
    P=json.loads((D/'46x92x82_m140713_Q_D82-joint-cross-group-certificate.json').read_text());W0=P['widths'];GA,GB=P['axes'];J=json.loads((p/'F40-CROSS-GROUP-CHANNEL-46x92x82-f37323-add1.json').read_text());z=next(y for y in J['results']if y['basis']==P['basis']);G=z['gauge'];M=actual(G,N,Q,W,r);changes=P['changes'];expect=P['nominal_rank']
 else:
    P=json.loads((p/'46x86x57_m97114_Q_F74-local-masked-and-cross-group-certificate.json').read_text());J=json.loads((p/'F40-CROSS-GROUP-CHANNEL-46x92x82-f37323-add1.json').read_text());GA,GB=J['axes'];a,x,y,c0,k=P['params'];W0=[[a,a],[y,y,x,x],[c0+k]*r+[c0]*(7-r)];z=next(y for y in J['results']if y['basis']==P['basis']);G=z['gauge'];M=actual(G,N,Q,W,r);changes=z['changes'];expect=P['rank']
 for U in changes:
    a=assignment(U);T=C(U['left'])*C(U['right']);M[U['pivot']]-=T
    for j,c in a:M[j]+=c*T
 # Input transfer records use the raw high charts; reconstruct physical gauges/fits independently.
 U=fmpq_mat([[N[i][0].entries()[a]/W[i]for i,j in Q]for a in range(8)]);aw,bw,cw=W0;assert tuple(map(sum,W0))==case
 Ga,Gb=[C(g)for g in (GA,GB)];Ia,Ib=Ga.inv(),Gb.inv();XY=native_axes([GA,GB,G],N,Q,W0);L=[];R=[]
 P=dict(zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)),map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True));price=[]
 for a0,((g,j),(a,b)) in enumerate(zip(Q,XY,strict=True)):
    A0=Ia*N[g][0]*Gb;ac=max(aw[i]for i in range(2)if any(A0[i,k]for k in range(4)));bc=max(bw[i]for i in range(4)if any(A0[k,i]for k in range(2)));L0=[[Ib[t,j] if q==u else 0 for j,u in product(range(4),range(r))]for t,q in product(range(4),range(r))if b<min(bc,bw[t])];R0=[[Ga[j,t] if q==u else 0 for u,j in product(range(r),range(2))]for q,t in product(range(r),range(2))if a<min(ac,aw[t])];LL=fmpq_mat(L0)if L0 else fmpq_mat(0,4*r);RR=fmpq_mat(R0)if R0 else fmpq_mat(0,2*r);assert zero(LL*M[a0])and zero(M[a0]*RR.transpose());L.append(LL);R.append(RR);price.append([P[tuple(sorted((a,b,2*w+i*(max(cw)-w))))]for i in range(4)])
 return M,U,price,(L,R),Q,XY

def assignment(C0):return [(int(j),fmpq(str(c)))for j,c in C0['receivers']]
def circuits(U,cap):
   R=[]
   for k in range(3,cap+1):
      for I in combinations(range(U.ncols()),k):
         Z=null(cols(U,I));
         if Z.ncols()!=1 or not all(Z.entries()):continue
         for j,h in enumerate(I):R.append((h,[(g,-Z[i,0]/Z[j,0])for i,g in enumerate(I)if i!=j]))
   return R

def search(M,U,P,Fits,rel):
  J=list(map(rankfactor,M));n=len(M);dims=[x.ncols()for x,y in J];AL=[null(A.transpose()).transpose()for A,B in J];AR=[null(B).transpose()for A,B in J];t0=time.time();counts=Counter();base=sum(P[i][v]for i,v in enumerate(dims));Best=None;win=base
  for h,receivers in rel:
    L,R=J[h];s=dims[h]
    if not s:continue
    K=[i for i,z in receivers];spans={i:(AL[i]*L,AR[i]*R.transpose())for i in K};fits1=tuple(Fits[0][i]*L for i in K);fits2=tuple(Fits[1][i]*R.transpose()for i in K)
    for i,c in receivers:
      if not dims[i]:continue
      A,B=J[i];xx=ys(A.transpose());yy=ys(B);X=rows(A,xx).inv()*rows(L,xx);Y=cols(R,yy)*cols(B,yy).inv();T0=c*(Y*X)
      others=[j for j in K if j!=i]
      for S in product((0,1,2),repeat=len(others)):
        if S.count(2)>1:continue
        q=null(stack0([*fits1,spans[i][0],*(spans[j][0]for j,m in zip(others,S,strict=True)if m==0)],s));r=null(stack0([*fits2,spans[i][1],*(spans[j][1]for j,m in zip(others,S,strict=True)if m==1)],s));counts['ambient cases']+=1
        if not q.ncols()or not r.ncols():continue
        H=r.transpose()*q;V=r.transpose()*T0*q;z=solve(H,V);counts['paired tested']+=1
        if z is None:continue
        x,y=z;x=q*x;y=r*y;assert (y.transpose()*x)[0,0]==1 and (y.transpose()*T0*x)[0,0]==-1;T=(L*x)*(y.transpose()*R);counts['verified exceptional']+=1
        M1=M.copy();M1[h]-=T
        for k,b in receivers:M1[k]+=b*T
        d1=[Y.rank()for Y in M1];assert d1[h]+1==dims[h] and d1[i]+1==dims[i];cost=sum(P[j][v]for j,v in enumerate(d1))
        if cost<win:
          win=cost;replay(U,M,M1);assert all(zero(Fits[0][j]*M1[j])and zero(M1[j]*Fits[1][j].transpose())for j in range(len(M)));Best=dict(old=base,rank=cost,pivot=h,designated=i,relation=[(g,str(c))for g,c in receivers],raw=sha(T),before=dims,after=d1,positive_Fits_verified=True);print('improved',Best['old'],cost,h,i,receivers,time.time()-t0,flush=True)
  return Best,counts

def toy():
 H=E(2);K=fmpq_mat([['-5/4',0],[0,'-5/8']]);x,y=solve(H,K);assert (y.transpose()*x)[0,0]==1 and (y.transpose()*K*x)[0,0]==-1
 print('toy',sha(x),sha(y),flush=True)
if __name__=='__main__':
 toy();case=tuple(map(int,sys.argv[1].split(',')));M,U,P,Fits,_,_=chart(case);rel=circuits(U,int(sys.argv[2]));print('circuits pivots',len(rel), 'rank',sum(P[i][m.rank()]for i,m in enumerate(M)),flush=True);B,K=search(M,U,P,Fits,rel);O=dict(case=case,allowed_circuit_arity=int(sys.argv[2]),circ=len(rel),result=B,counts=K);(p/('F98-EXCEPTIONAL-DROP-'+'x'.join(map(str,case))+'.json')).write_text(json.dumps(O,indent=2)+'\n');print({k:v if k!='result'else (v['rank']if v else None)for k,v in O.items()},flush=True)
