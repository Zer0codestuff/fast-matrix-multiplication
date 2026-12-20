"""Test one-excess rank-one completion and rank-deficient anchors on heldout exact affine strata."""
from pathlib import Path
from itertools import product, permutations, combinations, combinations_with_replacement
import argparse, json, math, sys, numpy as np
from sympy import symbols, sympify, Rational
p=argparse.ArgumentParser();p.add_argument('--out',required=True);p.add_argument('--source',default='C-FMM-534-Ballard-ten-anchor-chart-witness.json');p.add_argument('--only',default='203,294');a=p.parse_args();h=Path('fmm_Ballard_ten_anchor_scout.py').read_text();i=h.index("P=argparse.ArgumentParser()");h=h[:i]+h[h.index('F,U=seed()',i):h.index('out={}\nfor')];exec(h)

def mons(T,k):
 d,b,c=T.shape;der=list(combinations_with_replacement(range(d),k));Ix={a:i for i,a in enumerate(der)};cc=np.array([[Ix[tuple(sorted(t))] for t in product(range(d),repeat=k)]]);patt=list(combinations(range(b),k));qatt=list(combinations(range(c),k));tab=[]
 for I,J in product(patt,qatt):
  L=np.zeros(d**k,dtype=np.int64)
  for pi in permutations(range(k)):
   w=(-1)**sum(pi[i]>pi[j] for i,j in combinations(range(k),2));v=T[:,I[0],J[pi[0]]];
   for i in range(1,k):v=np.multiply.outer(v,T[:,I[i],J[pi[i]]])%p0
   L=(L+w*v.ravel())%p0
  S=np.zeros(len(der),dtype=np.int64);np.add.at(S,cc.ravel(),L);tab.append(S%p0)
 return np.asarray(tab,dtype=np.int64).reshape(-1,len(der))

def calc(T,x):
 d,b,c=T.shape;X=np.einsum('i,ijk->jk',x,T)%p0;s=rank(X);N=null(X);P=null(X.T).T;Q=T@N%p0;W=P@T%p0;both=np.hstack((Q.reshape(d,-1),W.reshape(d,-1)));ind=rref(both.T)[1];m=len(ind);l=rank(Q.transpose(0,2,1).reshape(-1,b));r=rank(W.reshape(-1,c));
 t=d-1;delta=t-m;D={}
 for k in (delta,delta+1):
  if k not in (0,1,2):continue
  q=k+2
  if q>min(b,c)-s and q>max(b,c)-s:continue
  G=np.vstack((mons(Q[ind,:,:],q),mons(W[ind,:,:],q)));rho=rank(G);bound0=m if k!=1 else min(j*j+math.comb(m+1-j,2) for j in range(m+1));D[q]=[rho,math.comb(m+q-1,q)-bound0]
 return dict(rank=s,left=l,right=r,m=m,quadrics=D)
D=json.loads(Path(a.source).read_text());out={}
for ix,rr in D.items():
 if ix not in a.only.split(','):continue
 data=[]
 for z in rr:
  m=z['mode'];d,b,c=z['dims'];k=z['k'];ids=z['ids'];W=[term[ids,j,:].T[z['coords'][j],:] for j in range(3)];A,B,C=[W[(m+j)%3] for j in range(3)];T=np.einsum('ir,jr,kr->ijk',A,B,C);xs=symbols('a:'+str(d));i=z['eliminated'];e=sympify(z['elimination']);L=[]
  for ell,(q,w) in enumerate(zip(z['strata'],z['witnesses'])):
   if q['tags']!='linear' or 'proved' in w:continue
   S={symbols(u):sympify(w) for u,w in q['subs'].items()};v=[u.subs(S,simultaneous=True) for u in xs];v[i]=e.subs(dict(zip(xs,v)),simultaneous=True);u=tuple(symbols(t) for t in q['vars']);assert all(s.free_symbols<=set(u) for s in v)
   res=[];I=set()
   for q0 in product(range(-1,3),repeat=len(u)):
    par=dict(zip(u,q0));x=[Rational(w.subs(par)) for w in v];q1=np.asarray([int(u.p)*pow(int(u.q),-1,p0)%p0 for u in x],dtype=np.int64);q2=calc(T,q1);
    z0=str(q2)
    if z0 in I:continue
    I.add(z0);res.append([list(map(str,x)),q2])
   print(ix,m,ell,len(u),res,flush=True);L.append(dict(stratum=ell,vars=list(map(str,u)),results=res))
  data.append(dict(mode=m,hyperplane=z['hyperplane'],results=L))
 out[ix]=data;Path(a.out).write_text(json.dumps(out,indent=2))
