"""Rank-neutral exact transfer walks before cross-group rank-decreasing substitutions."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as F
from random import Random
import sys,json,time
from flint import fmpq_mat,fmpq
from sympy import Matrix
from F33_p7_pencil_atlas import source,C
from F35_p7_pencil_uneven_ab import native_axes
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,try_column,replay,actual,sha,search
p=Path(__file__).parent;D=p.parent/'astra-D'
def canon_col(A):
 J=[]
 for u in range(A.ncols()):
    z=cols(A,[u]);s=next(x for x in z.entries()if x);J.append(z/s)
 if len(J)==2:
    for t in (1,-1):
      z=J[0]+t*J[1];s=next(x for x in z.entries()if x);J.append(z/s)
 return J

def allmoves(M,U,Fits,relations):
 J=[rankfactor(V)for V in M];k=[L.ncols()for L,R in J];AL=[null(A.transpose()).transpose()for A,B in J];AR=[null(B).transpose()for A,B in J];bb=M[0].nrows();cc=M[0].ncols();seen=set()
 for I,c0 in relations:
   if any(not k[i]for i in I):continue
   for s in range(1,(1<<len(I))-1):
      K=[I[h]for h in range(len(I))if s>>h&1];S=[i for i in I if i not in K];L=fmpq_mat([x for g in K for x in AL[g].tolist()]+[x for g in I for x in Fits[0][g].tolist()]);R=fmpq_mat([x for g in S for x in AR[g].tolist()]+[x for g in I for x in Fits[1][g].tolist()]);Z=null(L);V=null(R)
      for x,y in product(canon_col(Z),canon_col(V)):
         H0=x*y.transpose();finger=(I,tuple(H0.entries()));
         if finger in seen:continue
         seen.add(finger)
         for t in (1,-1,2,-2,F(1,2),F(-1,2)):
           u=fmpq(str(t));V=[]
           for j,k0 in zip(I,c0,strict=True):
              E=M[j]+u*k0*H0;rho=E.rank();assert rho<=k[j];V.append((j,E,rho));
           yield V,dict(groups=I,multipliers=[str(x)for x in c0],factor_checked_same_first=True,left=sha(x),right=sha(y.transpose()),amplitude=str(u),ranks=[(i,k[i],r)for i,E,r in V]);

def run(triple_limit):
 t0=time.time();dim,f,N,Q,W,_=source();J=json.loads((p/'F40-CROSS-GROUP-CHANNEL-46x92x82-f3770-add1.json').read_text());z=min(J['results'],key=lambda t:t['rank']);r=J['axis_cut'];Ga,Gb=[C(Matrix(g).tolist())for g in J['axes']];Ia,Ib=Ga.inv(),Gb.inv();aw,bw,_=J['widths'];raw=[N[i][0]/W[i]for i,j in Q];U=fmpq_mat([[A.entries()[i]for A in raw]for i in range(8)]);H=native_axes([*J['axes'],z['gauge']],N,Q,J['widths']);V=[];Fit=[[],[]];Price=dict(zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)),map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True));Pr=[];n=J['shape'][2]//7
 for (L,R),q0,(a,b),A in zip(z['factorization'],z['new_ranks'],H,raw,strict=True):
    M=(C(L)*C(R))if q0 else fmpq_mat(4*r,r*2);V.append(M);A=Ia*A*Gb;ac=max(aw[i]for i in range(2)if any(A[i,k]for k in range(4)));bc=max(bw[i]for i in range(4)if any(A[k,i]for k in range(2)));X=[[Ib[t,j]if q==u else 0 for j,u in product(range(4),range(r))]for t,q in product(range(4),range(r))if b<min(bc,bw[t])];Fit[0].append(fmpq_mat(X)if X else fmpq_mat(0,4*r));X=[[Ga[j,t]if q==u else 0 for u,j in product(range(r),range(2))]for q,t in product(range(r),range(2))if a<min(ac,aw[t])];Fit[1].append(fmpq_mat(X)if X else fmpq_mat(0,r*2));Pr.append([Price[tuple(sorted((a,b,2*n+h)))]for h in range(3)]);
 assert sum(Pr[i][v.rank()]for i,v in enumerate(V))==z['rank'];Q0=V.copy();relations=[]
 for q in range(3,triple_limit+1):
   for T in combinations(range(23),q):
      A=cols(U,T);N0=null(A)
      if N0.ncols()!=1 or not all(N0.entries()):continue
      G=N0.entries();relations.append((T,[t/G[0]for t in G]))
 print('minimal relations',len(relations),'sec',time.time()-t0,flush=True)
 cand=list(allmoves(V,U,Fit,relations));print('neutral and favourable states',len(cand),'sec',time.time()-t0,flush=True);best=z['rank'];R=[];rng=Random(519);rng.shuffle(cand);seen=set()
 for i,(delta,M0) in enumerate(cand):
    K=V.copy();
    for j,S,v in delta:K[j]=S
    st=tuple((j,tuple(S.entries()))for j,S,v in delta)
    if st in seen:continue
    seen.add(st);record=[M0];old=sum(Pr[g][x.rank()]for g,x in enumerate(K));
    while True:
       P0,ct=search(K,U,Pr,Fit,True)
       if P0 is None:break
       cert,changes=P0;record.append(cert)
       for g,W0 in changes:K[g]=W0
    cost=sum(Pr[g][x.rank()]for g,x in enumerate(K));
    if cost<best:
       best=cost;replay(U,Q0,K);R.append(dict(rank=cost,old=z['rank'],after_neutral=old,operations=record,new_ranks=[V0.rank()for V0 in K],factorization=[(sha(A),sha(B))for A,B in map(rankfactor,K)]));print('winner',cost,i,old,'moves',len(record),time.time()-t0,flush=True)
    if i%100==0:print('at',i,'best',best,time.time()-t0,flush=True)
 out=dict(shape=J['shape'],widths=J['widths'],axis_cut=r,source=f,basis=z['basis'],axes=J['axes'],gauge=z['gauge'],old=z['rank'],new=best,relations=len(relations),states=len(seen),positive=R,sec=time.time()-t0)
 (p/f'F47-NEUTRAL-CROSS-GROUP-WALK-width{triple_limit}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items()if k not in ('positive','axes','gauge')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
