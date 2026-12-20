"""Finite modular scout for the universal repeated-row / pure-power anchor certificate C565."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement
from math import factorial,prod
import argparse,json,random,numpy as np
from flint import nmod_mat
p=argparse.ArgumentParser();p.add_argument('--out',required=True);p.add_argument('--only',required=True);p.add_argument('--tries',type=int,default=80);p.add_argument('--dense',type=int,default=5);a=p.parse_args();H=Path('fmm_Ballard_ten_anchor_scout.py').read_text();i0=H.index("P=argparse.ArgumentParser()");exec(H[:i0]+H[H.index('F,U=seed()',i0):H.index('out={}\nfor')]);rng=random.Random(565)


def norm(x):
 u=np.flatnonzero(x%p0)
 return tuple(x*pow(int(x[u[0]]),-1,p0)%p0) if len(u) else tuple(x%p0)

def md(M):return int(nmod_mat((M%p0).tolist(),p0).det())

def cod(B,m,SS):
 return np.asarray([[md(B[np.ix_(I,S)]) for S in SS] for I in combinations(range(len(B)),m)],dtype=np.int64)

def mon(D,k):
 A=list(combinations_with_replacement(range(D),k));E=[tuple(z.count(j) for j in range(D)) for z in A];return E,{e:i for i,e in enumerate(E)}

def coeff(A,S,E):
 n=A.shape[0];D={(0,)*n:1}
 for j in S:
  W={}
  for v,c in D.items():
   for i,x in enumerate(A[:,j]):
    if x:
     u=v[:i]+(v[i]+1,)+v[i+1:];W[u]=(W.get(u,0)+int(x)*c)%p0
  D=W
 return [D.get(v,0) for v in E]

def power(x,E,k):return [factorial(k)//prod(factorial(e) for e in w)*prod(pow(int(a),e,p0) for a,e in zip(x,w))%p0 for w in E]

J=json.loads(Path('C-FMM-414-Ballard-ten-koszul-survivors.json').read_text())['survivors'];out={}
for ix in a.only.split(','):
 z=J[int(ix)];ids=z['ids'];W=[term[ids,j,:].T for j in range(3)];R=[rref(V.T)[1] for V in W];W=[V[k,:] for V,k in zip(W,R)];L=[];stats=[]
 for m in sorted(range(3),key=lambda j:-len(W[j])):
  for flip in (0,1):
   A,B,C=[W[(m+j)%3] for j in (0,1+flip,2-flip)];d,b,c=map(len,(A,B,C));k=10-d
   if c<k+2 or b<k or k<2:continue
   U=np.einsum('ir,jr,kr->jik',A,B,C).reshape(b,d*c);D={};one=[]
   for u in set(sample(B))|{norm(q) for q in [*np.eye(b,dtype=np.int64),*[v+d*w for v,w in combinations(np.eye(b,dtype=np.int64),2) for d in (-1,1)]]}:
    M=(np.asarray(u,dtype=np.int64)@U).reshape(d,c)%p0;S,R0=rref(M.T)
    if len(S)==1:one.append((u,M,S[0]))
    if len(S)!=2:continue
    key=tuple(map(tuple,S));D.setdefault(key,[]).append((u,M))
   cand=[]
   for key,V in D.items():
    q=np.asarray(key,dtype=np.int64);K=null(q);
    V=V+[(u,M) for u,M,s in one if not np.any((s@K)%p0)]
    if len(V)>1:cand.append((q,V))
   cand.sort(key=lambda z:-len(z[1]));worked=set();nn=0;ok=0;counts=[m,flip,len(D),len(cand),len(one),0,0];
   SS=list(combinations(range(A.shape[1]),k));E,_=mon(d,k);B0=cod(B,k,SS);P0=np.asarray([coeff(A,S,E) for S in SS],dtype=np.int64)
   for planes,V in cand:
    lam=set(norm(planes[0]+l*planes[1]) for l in (-3,-2,-1,0,1,2,3));lam.add(norm(planes[1]));
    pairs=list(combinations(V,2));rng.shuffle(pairs);pairs=pairs[:a.tries]
    for (u,L0),(v,L1) in pairs:
     for ell in sorted(lam,key=lambda q:(sum(int(t!=0) for t in q),sum(min(int(t),p0-int(t)) for t in q))):
      H=null(np.asarray([ell],dtype=np.int64));
      M0=H.T@L0%p0;M1=H.T@L1%p0
      if rank(M0)!=1 or rank(M1)!=1:continue
      q0=norm((M0.T)[next(j for j in range(c) if any(M0[:,j]))]);q1=norm((M1.T)[next(j for j in range(c) if any(M1[:,j]))]);
      if q0!=q1:continue
      aa=np.vstack((M0[np.flatnonzero(np.any(M0,axis=1))[0],:],M1[np.flatnonzero(np.any(M1,axis=1))[0],:]));aa,rr=rref(aa)
      if len(rr)!=2:continue
      key=(ell,*tuple(map(tuple,aa)))
      if key in worked:continue
      worked.add(key);cc=(null(aa).T@C)%p0;C0=cod(cc,k,SS);G=((B0[:,None,:]*C0[None,:,:]).reshape(-1,len(SS))@P0)%p0;f=np.asarray(power(ell,E,k),dtype=np.int64);nr=rank(G);nn+=1
      if rank(np.vstack((G,f)))==nr:
       o=dict(ids=ids,mode=m,flip=flip,coords=R,dims=[d,b,c],case=int(ix),k=k,hyperplane=list(map(int,ell)),left1=list(map(int,u)),left2=list(map(int,v)),right=aa.tolist(),minor_rank=nr);L.append(o);ok+=1;print('hit',o,flush=True)
       if ok>=3:break
     if ok>=3:break
    if ok>=3:break
   counts[5]=ok;counts[4]=nn;stats.append(counts);print(ix,counts,flush=True)
   if ok:break
  if L:break
 out[ix]=dict(hits=L,statistics=stats);Path(a.out).write_text(json.dumps(out,indent=2))
