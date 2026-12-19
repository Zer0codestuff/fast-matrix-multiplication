"""One-extra-pencil closure and exact Q paired rank: rank-valued high channels, not support alone."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import product
import sys,json,time
from flint import fmpq_mat,fmpq
from sympy import Matrix,eye
import numpy as np
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F31_p7_channel_rank_witnesses import C
p=Path(__file__).parent;D=p.parent/'astra-D'

def source():
 q=(2,4,7);f='known/section7/2x4x7-r46-perminov_ZT-b97b60c.json';src=next(z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')==f)
 T=outer_read(q,src); N=[(C(x.tolist()),C(y.tolist()),C(z.tolist()))for x,y,z in T];O=defaultdict(list);W=[]
 for i,(A,_,__)in enumerate(N):
   z=next(x for x in A.entries()if x);O[tuple(map(str,(A/z).entries()))].append(i);W.append(z)
 Q=list(O.values());assert all(len(p)==2 for p in Q)and len(Q)==23
 return q,f,N,Q,W,T

def canon(M,cap=7):
 V,d=M.rref()
 if d>cap:return None
 return tuple(tuple(V[i,j]for j in range(7))for i in range(d))
def mat(V):return fmpq_mat(V)if V else fmpq_mat(0,7)
def annih(V):
 if not V:return fmpq_mat([[int(i==j)for j in range(7)]for i in range(7)])
 pp=[next(j for j,x in enumerate(V[i])if x)for i in range(len(V))];qq=[k for k in range(7)if k not in pp];X=fmpq_mat(7,len(qq))
 for k,h in enumerate(qq):
    X[h,k]=1
    for s,i in enumerate(pp):X[i,k]=-V[s][h]
 return X

def spaces(checkpoint,h,N,Q,W,cap,extend):
 M=[X[2].transpose()if h=='left'else X[1]for X in N]
 L={tuple(tuple(fmpq(x)for x in row)for row in X)for m,T in checkpoint[h]for X in T};L0=sorted(L,key=lambda X:(len(X),tuple(tuple(str(x)for x in v)for v in X)))
 old=len(L)
 pencils=set()
 if extend:
   for i,j in Q:
      for v in ['-3','-2','-1','-1/2','1/2','1','2','3']:
        Z=canon(M[i]-fmpq(v)*M[j],cap); 
        if Z:pencils.add(Z)
   current=L0
   for rep in range(extend):
      fresh=[]
      for X in current:
         if len(X)==cap:continue
         for Y in pencils:
            Z=canon(mat(X+Y),cap)
            if Z is not None and Z not in L:fresh.append(Z);L.add(Z)
      L0+=fresh;current=fresh
 A=[];dep=[];rat=[];ker=[]
 for X in L0:
    Z=annih(X);ker.append(Z);J=[(Y*Z).entries()for Y in M];A.append([int(any(w))for w in J]);rho=[];r=[]
    for i,j in Q:
       U,V=J[i],J[j];s=next((k for k,x in enumerate(U)if x),None);q0=0
       if s is not None and V[s]:
          q=V[s]/U[s]
          if all(y==q*x for x,y in zip(U,V,strict=True)):q0=q
       rho.append(q0)
    dep.append([int(bool(x))for x in rho]);rat.append(rho)
 print(h,'old/new',old,len(L0),'pencils',len(pencils),'dependencies',Counter(sum(x)for x in dep),flush=True)
 return L0,ker,np.array(A,dtype=np.int8),np.array(dep,dtype=np.int8),rat

def pair(K,L,r):
 P0=K.transpose()*L
 if P0.rank()<r:return None
 P=Matrix([[F(str(P0[i,j]))for j in range(P0.ncols())]for i in range(P0.nrows())]);rows=P.T.rref()[1][:r];cols=P.extract(rows,range(P.cols)).rref()[1][:r]
 X=Matrix([[F(str(K[i,j]))for j in rows]for i in range(7)]);Y=Matrix([[F(str(L[i,j]))for j in cols]for i in range(7)]);G=Matrix.hstack(Y,*X.T.nullspace());assert G.det()
 return G

def check(G,G0,T,Q,W,r,H,price):
 k=C(G.tolist());I=k.inv();G0=C(G0.tolist());J=G0.inv();X=C([[k[i,j]for j in range(r)]for i in range(7)]);Y=C([[I[i,j]for j in range(7)]for i in range(r)]);score=0;z=[];us=[]
 for i,j in Q:
   U,V=[(T[t][1]*X).entries()for t in (i,j)];S,T0=[(Y*T[t][2]).entries()for t in(i,j)];A=J*T[i][0];hx=max(H[k]for k in range(2)if any(A[k,l]for l in range(4)))
   h=max(min(hx,max(H[u]for u in range(2)if any((T[t][2]*G0)[k,u]for k in range(7))))for t in(i,j))
   V0=C([[W[i]*x*s+W[j]*y*t for s,t in zip(S,T0,strict=True)]for x,y in zip(U,V,strict=True)])
   v=V0.rank();u=int(any(U)and any(S))+int(any(V)and any(T0));score+=price[h][v];z.append(v);us.append(u)
 return score,z,us

def run(r,extend):
 tm=time.time();dim,f,N,Q,W,T=source();old=json.loads((D/f'audit_D61_r{r}_span_checkpoint.json').read_text());L,L0,X,B,BR=spaces(old,'left',N,Q,W,7-r,extend);R,R0,Y,C0,CR=spaces(old,'right',N,Q,W,7-r,extend)
 # The measured prices are independent of the p7 gauge once each channel rank is known.
 P=dict(zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)),map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True))
 D0=json.loads((D/'audit_D64_joint_p2_p7_exact_price_result.json').read_text())['ranks'];D0=[z for z in D0 if z['orientation'][2]%7==r];
 cases=[]
 for z in D0:
    O=z['orientation'];G0=Matrix(z['gauges'][0]);c0=O[2]//7;b=O[1]//4;H=z['partitions'][0];Gm=C(G0.tolist());J=Gm.inv();price={h:tuple(P[tuple(sorted((h,b,2*c0+k)))]for k in range(3))for h in set(H)}
    Pr=[]
    for i,j in Q:
       A=J*N[i][0];hx=max(H[k]for k in range(2)if any(A[k,l]for l in range(4)))
       h=max(min(hx,max(H[u]for u in range(2)if any((N[t][2]*Gm)[k,u]for k in range(7))))for t in(i,j));Pr.append(price[h]);
    c1,profile,raw=check(Matrix(z['gauges'][2]),G0,N,Q,W,r,H,price);assert sum(Pr[x][v]for x,v in enumerate(raw))==z['rank'];cases.append((z,G0,H,price,np.array(Pr,dtype=np.int64),c1,profile,raw))
 if not cases:return
 lo=np.array([i for i,j in Q]);hi=np.array([j for i,j in Q]);XL=X[:,lo];XH=X[:,hi];YL=Y[:,lo];YH=Y[:,hi]
 incumbents=[z for _,__,___,____,_____,z,v,t in cases];res=[None]*len(cases);counts=Counter();visited={};lb=[0,8,14,20,25,31,37,43][r]
 for u in range(0,len(L),24):
    e=min(len(L),u+24)
    A0=XL[u:e,None,:]&YL[None,:,:];B0=XH[u:e,None,:]&YH[None,:,:];V0=A0+B0-((A0&B0)&(B[u:e,None,:]|C0[None,:,:]));assert V0.max()<=2
    # Generic dependency overlap can make a joint cancellation. Check equality of exact small ratios only on the overlap.
    ijk=np.nonzero(A0&B0&B[u:e,None,:]&C0[None,:,:]);
    for i,j,k in zip(*ijk):
       a,b=Q[k]
       if W[a]+W[b]*BR[u+i][k]*CR[j][k]==0:V0[i,j,k]=0
    valid=V0.sum(2)>=lb
    for h,(z,G0,H,price,Pr,base,profile,raw)in enumerate(cases):
      F0=np.sum(Pr[np.arange(23),V0],axis=2);picks=np.nonzero((F0<incumbents[h])&valid)
      for xx in np.argsort(F0[picks]):
        i,j=(int(p[xx])for p in picks);c=int(F0[i,j]);
        if c>=incumbents[h]:break
        l=u+i;key=l,j
        if key not in visited:visited[key]=pair(L0[l],R0[j],r)
        H0=visited[key];counts['candidate checks']+=1
        if H0 is None:continue
        cost,V1,U1=check(H0,G0,N,Q,W,r,H,price);assert all(x<=y for x,y in zip(V1,V0[i,j])),(V1,V0[i,j]);assert cost<=c
        if cost<incumbents[h]:
          counts['improvements']+=1;incumbents[h]=cost;A1=[[[str(x)for x in row]for row in G.tolist()]for G in (G0,eye(4),H0)];res[h]=dict(shape=z['orientation'],input_prior=z['rank'],baseline_existing_compression=base,rank=cost,groups=Q,raw_bins=U1,channel_ranks=V1,rust_projection=[l,j],det=str(H0.det()),gauges=A1,widths=z['partitions']);print('winner',z['orientation'],z['rank'],base,cost,Counter(V1),'elapsed',time.time()-tm,flush=True)
    if u%480==0:print('at',u,len(L),len(R),incumbents,'sec',time.time()-tm,flush=True)
 J=dict(r=r,extend=extend,scope='paired exact rational rank for all ambient pairs in generated finite atlas; does not exclude other pencil values or subflags',span_count=[len(L),len(R)],counts=counts,incumbent=incumbents,improvements=[z for z in res if z],source=f,seconds=time.time()-tm)
 (p/f'F33-P7-PENCIL-ATLAS-r{r}-step{extend}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k!='improvements'},flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
