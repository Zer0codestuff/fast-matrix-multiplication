"""Exact polynomial anchor witness on affine linear strata from C533 (initial rational implementation)."""
from pathlib import Path
from itertools import combinations,product
import argparse,json,math,random
from sympy import Matrix,Poly,QQ,symbols,sympify,factor_list,expand
from sympy.polys.matrices import DomainMatrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import numpy as np
F,U=seed();term=np.concatenate([np.repeat(F[:,None,:],3,axis=1),*[np.roll(U[:3],i,axis=1) for i in range(3)],*[np.roll(U[3:],i,axis=1) for i in range(3)]])
P=argparse.ArgumentParser();P.add_argument('--source',required=True);P.add_argument('--out',required=True);P.add_argument('--only',default='*');P.add_argument('--samples',type=int,default=5);a=P.parse_args();rng=random.Random(534)

def cut(M,v,k):
 A=M.subs(v) if v else M;I=list(A.T.rref()[1])[:k]
 if len(I)<k:return None
 J=list(A[I,:].rref()[1])[:k]
 if len(J)<k:return None
 D=M[I,J];d0=DomainMatrix.from_Matrix(D,extension=True).det();return (expand(DomainMatrix.from_Matrix(D,extension=True).domain.to_sympy(d0)),I,J)

def qq(M,g):
 d=len(M);b,c=M[0].shape;IJ=list(combinations(range(b),2));KL=list(combinations(range(c),2));E=[];cols=list(combinations(range(d),2));P0=[(i,i) for i in range(d)]+cols
 for (i,j),(k,l) in product(IJ,KL):
  E.append([expand(M[s][i,k]*M[t][j,l]-M[s][i,l]*M[t][j,k] +(M[t][i,k]*M[s][j,l]-M[t][i,l]*M[s][j,k] if s!=t else 0)) for s,t in P0])
 return Matrix(E) if E else Matrix.zeros(0,len(P0))

def proof(T,M,h,d,k,u0,v):
 # Find a single polynomial whose nonzero locus excludes this point's anchor profile.
 pivot=cut(M,v,k)
 if pivot is None:return None
 de,I,J=pivot;
 if not de:return None
 D=M[I,J];E=D.adjugate();b,c=M.shape;K=[j for j in range(c) if j not in J];L=[i for i in range(b) if i not in I];N=Matrix.zeros(c,len(K));Q=Matrix.zeros(len(L),b)
 A=-E*M[I,K];B=-M[L,J]*E
 for i,j in enumerate(J):N[j,:]=A[i,:];Q[:,I[i]]=B[:,i]
 for i,j in enumerate(K):N[j,i]=de
 for i,j in enumerate(L):Q[i,j]=de
 N=N.applyfunc(expand);Q=Q.applyfunc(expand)
 V=[(s*N).applyfunc(expand) for s in T];W=[(Q*s).applyfunc(expand) for s in T]
 if b>=d and (bb:=cut(Matrix.hstack(*V),v,d)) is not None:return de*bb[0],['B',I,J,bb[1],bb[2]]
 if c>=d and (cc:=cut(Matrix.vstack(*W),v,d)) is not None:return de*cc[0],['C',I,J,cc[1],cc[2]]
 VV=[sum((u*s for u,s in zip(hh,V)),Matrix.zeros(*V[0].shape)).applyfunc(expand) for hh in h];WW=[sum((u*s for u,s in zip(hh,W)),Matrix.zeros(*W[0].shape)).applyfunc(expand) for hh in h]
 both=Matrix([[*list(s),*list(t)] for s,t in zip(VV,WW)]);rr=cut(both,v,d-1)
 if rr is None:return None
 G=qq(VV,u0).col_join(qq(WW,u0));p=math.comb(d,2)-(d-1)+1;gg=cut(G,v,p)
 if gg is None:return None
 return de*rr[0]*gg[0],['quadrics',I,J,rr[1],rr[2],gg[1],gg[2]]

def search(T,M,h,d,k,u,depth=0):
 if depth>8:return {'unresolved':'depth'}
 samples=[dict(zip(u,[q]*len(u))) for q in (0,-1,1,2,-2)]
 samples.extend(dict(zip(u,[rng.randint(-3,3) for _ in u])) for _ in range(a.samples));used=set();Z=[];gcd=None
 for v in samples:
  if tuple(v.values()) in used:continue
  used.add(tuple(v.values()))
  if not (res:=proof(T,M,h,d,k,u,v)):continue
  f,cert=res;f=Poly(f,*u,domain='QQ') if u else f
  Z.append({'at':{str(k):w for k,w in v.items()},'witness':cert,'polynomial':str(f.as_expr() if u else f)})
  if not u:return {'proved':'point','witnesses':Z}
  if f.total_degree()==0:return {'proved':'constant','witnesses':Z}
  if len(u)==1:
   gcd=f if gcd is None else gcd.gcd(f)
   if gcd.degree()==0:return {'proved':'coprime','witnesses':Z}
  else:
   _,ff=factor_list(f)
   if any(g.total_degree()!=1 for g,j in ff):continue
   break
 if not Z:return {'unresolved':'no witness'}
 if len(u)==1:_,ff=factor_list(gcd)
 elif not 'ff' in locals():return {'unresolved':'nonlinear','witnesses':Z}
 for f,j in ff:
  if f.total_degree()!=1:return {'unresolved':'algebraic branch','witnesses':Z,'factor':str(f.as_expr())}
 O=[];good=True
 for f,j in ff:
  g=f.as_expr();v=next(x for x in u if f.coeff_monomial(x));s=-g.subs(v,0)/f.coeff_monomial(v)
  b=search(T,M.subs(v,s),h,d,k,tuple(x for x in u if x!=v),depth+1);O.append({'eq':str(g),'branch':b});good &= 'proved' in b
 return {('proved' if good else 'unresolved'):'factors','witnesses':Z,'branches':O}

J=json.loads(Path(a.source).read_text());out={}
for ix,rr in J.items():
 if a.only!='*' and ix not in a.only.split(','):continue
 data=[]
 for z in rr:
  m=z['mode'];d,b,c=z['dims'];k=z['k'];ids=z['ids'];W=[term[ids,j,:].T[z['coords'][j],:] for j in range(3)];A,B,C=[W[(m+j)%3] for j in range(3)];T=[Matrix(q) for q in np.einsum('ir,jr,kr->ijk',A,B,C).tolist()];xs=symbols('a:'+str(d));H=Matrix([z['hyperplane']]);h=[list(q) for q in H.nullspace()];i=z['eliminated'];e=sympify(z['elimination']);L=[]
  for ell,q in enumerate(z['strata']):
   if q['tags']!='linear':L.append({'unresolved':q['tags']});continue
   S={symbols(u):sympify(w) for u,w in q['subs'].items()};v=[u.subs(S,simultaneous=True) for u in xs];v[i]=e.subs(dict(zip(xs,v)),simultaneous=True);u=tuple(symbols(t) for t in q['vars']);assert all(s.free_symbols<=set(u) for s in v)
   M=sum((w*q for w,q in zip(v,T)),Matrix.zeros(b,c));f=search(T,M,h,d,k,u);L.append(f);print(ix,m,z['hyperplane'],ell,len(u),f.get('proved',f.get('unresolved')),flush=True)
  data.append(z|{'witnesses':L,'proved':all('proved' in w for w in L)})
  out[ix]=data;Path(a.out).write_text(json.dumps(out,indent=2))
