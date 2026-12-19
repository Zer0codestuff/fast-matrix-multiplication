"""For Koszul gap 0/1, monomial obstructions inside a saturated side envelope."""
from pathlib import Path
from itertools import combinations,product
from math import comb
import argparse,json,math,numpy as np
from fmm_ballard_standard_cyclic_two_fixed import seed
from sympy import Matrix,QQ
P=argparse.ArgumentParser();P.add_argument('--profile',required=True);P.add_argument('--out',required=True);P.add_argument('--only',default='*');P.add_argument('--exact',action='store_true');a=P.parse_args();p=65521
F,U=seed();T1=np.concatenate((np.repeat(F[:,None,:],3,axis=1),*[np.roll(U[:3],i,axis=1) for i in range(3)]));T2=np.concatenate([np.roll(U[3:],i,axis=1) for i in range(3)]);term=np.concatenate((T1,T2))

def rref(A,p=p):
 R=A.copy()%p;pp=[];n=0
 for j in range(R.shape[1]):
    z=np.flatnonzero(R[n:,j]);
    if not len(z):continue
    i=n+z[0];R[[i,n]]=R[[n,i]];pp.append(j)
    R[n,:]=(R[n,:]*pow(int(R[n,j]),-1,p))%p
    v=R[:,j].copy();v[n]=0;R=(R-v[:,None]*R[n,:][None,:])%p
    n+=1
    if n==R.shape[0]:break
 return R[:n],pp

def null(A):
 R,I=rref(A);N=A.shape[1];J=[j for j in range(N) if j not in I];M=np.zeros((N,len(J)),dtype=np.int64)
 M[J,:]=np.eye(len(J),dtype=np.int64);M[I,:]=(-R[:,J])%p
 return M

def cmat(W,pp):
 A,B,C=W;d,b,c=map(len,W);T=np.einsum('ir,jr,kr->ijk',A,B,C);I=list(combinations(range(d),pp));J=list(combinations(range(d),pp+1));ix={w:i for i,w in enumerate(J)};trip=[];F=np.zeros((len(J)*c,len(I)*b),dtype=np.int64)
 for i,q in enumerate(I):
  for l in range(d):
   if l in q:continue
   j=ix[tuple(sorted((*q,l)))];s=(-1)**sum(x<l for x in q);trip.append((i,j,l,s));F[j*c:(j+1)*c,i*b:(i+1)*b]=s*T[l].T
 return F,trip,T,len(I),len(J)

def unit_monomials_basis(M,n):
 R,I=rref(M);free=[j for j in range(n) if j not in I]
 return {i for k,i in enumerate(I) if not np.any(R[k,free])}

def mons(V,d,c):
 # V[a,c,coordinate], rows of all rank-one minors, columns of degree 2 monomials
 n=V.shape[-1];MM=V.reshape(d,c,n);ii=list(combinations(range(d),2));jj=list(combinations(range(c),2));Q=list(product(ii,jj));i,j,k,l=(np.asarray(a,dtype='int64') for a in zip(*[(*x,*y) for x,y in Q]));U,T,S,R=MM[i,k,:],MM[j,l,:],MM[i,l,:],MM[j,k,:];I,J=np.triu_indices(n);G=(U[:,I]*T[:,J]-S[:,I]*R[:,J]+(U[:,J]*T[:,I]-S[:,J]*R[:,I])*(I!=J)[None,:])%p
 return G,list(zip(I.tolist(),J.tolist()))

def side(W,F,trip,T,ni,nj,flip,goal=9):
 A,B,C=W;d,b,c=map(len,W)
 if flip:
    F=F.T;trip=[(j,i,l,s) for i,j,l,s in trip];ni,nj=nj,ni;b,c=c,b;B,C=C,B;T=T.transpose(0,2,1)
 N=null(F.T).T.reshape(-1,nj,c);E=np.zeros((ni,N.shape[0],d,c),dtype=np.int64)
 for i,j,l,s in trip:E[i,:,l,:]=s*N[:,j,:]
 E=E.reshape(-1,d*c);K=null(E)
 local=(A[:,None,:]*C[None,:,:]).reshape(d*c,-1);q0=local[:,np.all(E@local%p==0,axis=0)];B2=np.hstack((q0,K));V=B2[:,rref(B2)[1]];n=V.shape[1]
 G,ij=mons(V,d,c);J=unit_monomials_basis(G,len(ij));killed={i for j,(i,k) in enumerate(ij) if i==k and j in J};active=set(range(n))-killed
 edges={i:{j for j in active if j!=i and ij.index((min(i,j),max(i,j))) not in J} for i in active};groups=[]
 while active:
  vis={min(active)};todo=list(vis)
  while todo:
   i=todo.pop()
   for j in edges[i]-vis:vis.add(j);todo.append(j)
  groups.append(sorted(vis));active-=vis
 D=T.transpose(0,2,1).reshape(d*c,b);sel=rref(V.T)[1]
 C0=inv_mod(V[sel,:])@D[sel,:]%p
 assert not np.any((V@C0-D)%p)
 obj=dict(side='R' if flip else 'L',rank_env=n,original_in_env=q0.shape[1],forced0=sorted(killed),groups=[(z,len(rref(C0[z,:])[1])) for z in groups])
 obj['proof']=bool((killed and np.any(C0[sorted(killed),:])) or sum(z for _,z in obj['groups'])>goal)
 return obj

def inv_mod(A):
 D= np.hstack((A,np.eye(len(A),dtype=np.int64)));R,J=rref(D);assert J==list(range(len(A)));return R[:,len(A):]
O={}
for ix,rr in json.loads(Path(a.profile).read_text()).items():
 if a.only!='*' and ix not in a.only.split(','):continue
 data=[]
 for rec in sorted(rr,key=lambda z:(max(0,z['target']-z['rank']),comb(z['dims'][0],z['p'])+comb(z['dims'][0],z['p']+1))):
  if rec['target']-rec['rank']>1:continue
  m=rec['mode'];ids=rec['ids'];W=[term[ids,j,:].T[I,:] for j,I in enumerate(rec['coords'])];W=W[m:]+W[:m]
  if 'projector' in rec:W[0]=np.asarray(rec['projector'],dtype=np.int64)@W[0]
  if 'projectors'in rec:W=[np.asarray(z,dtype=np.int64)@w for z,w in zip(rec['projectors'],W)]
  F,L,T,ni,nj=cmat(W,rec['p']);rrank=len(rref(F)[1]);assert rrank>=rec['rank']
  if rrank>rec['target']:
     data.append(rec|dict(proof=True,type='koszul'));break
  Z=[side(W,F,L,T,ni,nj,f,rec.get('goal',9)) for f in (False,True)]
  good=(any if rrank==rec['target'] else all)(z['proof'] for z in Z)
  data.append(rec|dict(proof=good,rank_exact_mod=rrank,envelopes=Z));
  if good:break
 if data:
  O[ix]=data;print(ix,[(z['p'],z['dims'],z['proof'],[(q['rank_env'],sum(y for _,y in q['groups']),q['proof']) for q in z.get('envelopes',[])]) for z in data],flush=True)
  Path(a.out).write_text(json.dumps(O,indent=2))
