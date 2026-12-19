"""Conservation split: reuse exact quotient for all common-half transfer linear witnesses."""
from itertools import product,combinations
from collections import Counter
import time
from flint import fmpq_mat
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,sha,replay,try_column,ys
from F149_shared_half_independent_receivers import kron,priced
from F141_post_nongauge_transfer_search import incidence_dirs
from F98_exceptional_receiver_cancel import E

def search(M,U,Pr,neutral_bound=1,max_sinks=2):
 T0=time.perf_counter();old=priced(M,Pr);vbest=old;best=None;ct=Counter();N0=len(M)
 for side in range(2):
   H=M if not side else [A.transpose() for A in M];P=[rankfactor(h)for h in H];dims=[L.ncols()for L,R in P];AN=[null(L.transpose()).transpose()for L,R in P]
   nr=H[0].ncols();Ar=[[U[i,g]for i in range(U.nrows())]for g in range(N0)];n0=U.nrows()*nr
   T1=[];start=[]
   for A,(L,R) in zip(Ar,P,strict=True):
      start.append(len(T1));T1.extend(kron(A,x)for x in R.tolist())
   start.append(len(T1));T=fmpq_mat(list(zip(*T1,strict=True)));j=ys(T);B=cols(T,j);ii=ys(B.transpose());J=rows(B,ii).inv();D=J*rows(T,ii)
   K=null(D);assert T*K==fmpq_mat(T.nrows(),K.ncols())
   V=E(nr);Q0=[];Qr=[]
   for g,A in enumerate(Ar):
      L=fmpq_mat(list(zip(*[kron(A,b)for b in V.tolist()],strict=True)))
      W=J*rows(L,ii);R=L-B*W
      Q0.append(R);Qr.append(W)
   # Remove row coordinates guaranteed zero after fixed quotient projection.
   Qlists=[Q.tolist()for Q in Q0];keep=[u for u in range(n0) if any(any(R[u])for R in Qlists)]
   Q0=[[A[u] for u in keep]for A in Qlists];Rvals=[B.tolist()for B in Qr]
   I={old:i for i,old in enumerate(j)};Kc={}
   for pi,(L,R) in enumerate(P):
      r=dims[pi]
      if not r:continue
      for x,fit in incidence_dirs([A*L for A in AN],r):
       Y=L*x
       included=[g for g in range(N0)if fit>>g&1 and g!=pi and dims[g]]
       extra0=[g for g in range(N0)if g!=pi and not fit>>g&1 and dims[g]+1<len(Pr[g])and Pr[g][dims[g]+1]-Pr[g][dims[g]]<=neutral_bound]
       for h in range(min(max_sinks,len(included))+1):
        for sink in combinations(included,h):
          N=[pi,*sink]; gain=sum(Pr[g][dims[g]]-Pr[g][dims[g]-1]for g in N)
          Vectors=[x]+[try_column(P[g][0],Y)for g in sink]
          if sink:
             L0=[]
             for g,v0 in zip(sink,Vectors[1:],strict=True):
                y=fmpq_mat(dims[g],1)
                for a,b in v0:y[a,0]=b
                L0.append(y)
             Vectors=Vectors[:1]+L0
          F=[];G0=[]
          for g,y in zip(N,Vectors,strict=True):
              F.append((y.transpose()*rows(K,list(range(start[g],start[g+1])))).tolist()[0]if K.ncols()else []);q=[0]*len(j)
              for v,c in enumerate(y.entries()):
                 if start[g]+v in I:q[I[start[g]+v]]=c
              G0.append(q)
          F=fmpq_mat(F)if K.ncols()else fmpq_mat(len(N),0);G0=fmpq_mat(G0);goal=fmpq_mat([[-1] for g in N])
          if gain<=old-vbest:continue
          full0=[g for g in included if g not in sink];a0=try_column(F,goal)
          for ex in [None]+[g for g in extra0 if (Pr[g][dims[g]+1]-Pr[g][dims[g]])<=max(1,gain-old+vbest)]:
             full=tuple(full0+([ex]if ex is not None else []));b0=None;O=None
             if a0 is not None:
                if ex is not None:continue
                b0=a0
             else:
                if not full:continue
                if full not in Kc:
                   Z=fmpq_mat([sum((Q0[g][i] for g in full),[])for i in range(len(keep))])if keep else fmpq_mat(0,nr*len(full))
                   if len(keep)!=0 and Z.ncols()==0:continue
                   q0=null(Z)
                   if not q0.ncols():Kc[full]=None
                   else:
                      D1=fmpq_mat([sum((Rvals[g][i]for g in full),[])for i in range(len(j))])
                      Kc[full]=(q0,D1*q0)
                c0=Kc[full]
                if c0 is None:continue
                O,H0=c0;D1=-(G0*H0)
                B0=fmpq_mat([u+v for u,v in zip(F.tolist(),D1.tolist(),strict=True)])
                b0=try_column(B0,goal)
             ct['cases']+=1
             if b0 is None:continue
             ct['feasible']+=1;V0=fmpq_mat(K.ncols(),1);V1=fmpq_mat(O.ncols(),1) if O is not None else None
             for i,a in b0:
                if i<K.ncols():V0[i,0]=a
                else:V1[i-K.ncols(),0]=a
             coef=K*V0;Z0={}
             if O is not None:
                c1=-(H0*V1);v0=O*V1
                for a,i in enumerate(j):coef[i,0]+=c1[a,0]
                for i,g in enumerate(full):Z0[g]=rows(v0,list(range(i*nr,(i+1)*nr))).transpose()
             M1=M[:]
             for g,(A,(L,R))in enumerate(zip(H,P,strict=True)):
                u=rows(coef,list(range(start[g],start[g+1]))).transpose()*R
                if g in Z0:u+=Z0[g]
                if not any(u.entries()):continue
                B=A+Y*u;M1[g]=B if not side else B.transpose()
             assert all(M1[g].rank()==dims[g]-1 for g in N)
             val=priced(M1,Pr)
             if val>=vbest:continue
             replay(U,M,M1);best=(M1,dict(old=old,after=val,side=side,pivot=pi,sinks=sink,optional=ex,direction=sha(Y),changes=[(g,dims[g],M1[g].rank())for g in range(N0)if M[g]!=M1[g]]));vbest=val
   ct[f'side {side} base rank']=len(j);ct[f'side {side} cache']=len(Kc)
 return best,dict(stats=ct,seconds=time.perf_counter()-T0)
