"""Sparse power-of-linear exclusion for low-rank slice loci via exact Cauchy–Binet coefficients."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement
from math import factorial,prod
import argparse,json,collections,numpy as np
from flint import nmod_mat,fmpz_mat,fmpq_mat
from fmm_ballard_standard_cyclic_two_fixed import seed
p=65521
P=argparse.ArgumentParser();P.add_argument('--source',required=True);P.add_argument('--skip',required=True);P.add_argument('--out',required=True);P.add_argument('--support',type=int,default=5);P.add_argument('--only',default='*');P.add_argument('--cap',type=int,default=60);P.add_argument('--full',action='store_true');P.add_argument('--mode',type=int);P.add_argument('--rankcap',type=int);a=P.parse_args();J=json.loads(Path(a.source).read_text())['survivors'];excluded={tuple(q) for q in json.loads(Path(a.skip).read_text())}
F,U=seed();terms=np.concatenate([np.repeat(F[:,None,:],3,axis=1),*[np.roll(U[:3],i,axis=1) for i in range(3)],*[np.roll(U[3:],i,axis=1) for i in range(3)]])
def pp(M):
 return [next(i for i in range(M.ncols()) if M[j,i]) for j in range(M.nrows()) if any(M[j,i] for i in range(M.ncols()))]

def coeff(A,S,no):
    n=A.shape[0];d={(0,)*n:1}
    for t in S:
       E=collections.defaultdict(int)
       for J,w in d.items():
          for i,v in enumerate(A[:,t]):
             if v:E[J[:i]+(J[i]+1,)+J[i+1:]]+=w*int(v)
       d=E
    return [d.get(m,0) for m in no]

def minors(A,k,S0):
 I=list(combinations(range(A.shape[0]),k));T=[]
 for r in I:
    M=[]
    for s in S0:
       M.append(int(fmpz_mat([[int(A[i,j]) for j in s] for i in r]).det()))
    T.append(M)
 return I,np.asarray(T,dtype=np.int64)

def matarray(M):return np.asarray([[int(M[i,j]) for j in range(M.ncols())] for i in range(M.nrows())],dtype=np.int64)

from sympy import symbols,Poly, groebner, Matrix, factor_list
def classify(es,x):
  cache=set();stats=[0];part=[]
  def run(eqs,vars,subs):
    if stats[0]>=a.cap:
       part.append(dict(tags='cap',vars=list(map(str,vars)),subs={str(k):str(v) for k,v in subs.items()}));return
    stats[0]+=1
    eqs=sorted({v.expand() for v in eqs if v!=0},key=str)
    if any(v.is_number and v!=0 for v in eqs):return
    if not vars or not eqs:
       part.append(dict(tags='linear',vars=list(map(str,vars)),subs={str(k):str(v) for k,v in subs.items()}));return
    G=groebner(eqs,*vars,domain='QQ',order='grevlex')
    if list(G)==[1]:return
    key=tuple(map(str,G)),tuple(sorted((str(k),str(v)) for k,v in subs.items()))
    if key in cache:return
    cache.add(key)
    split=[];linear=[]
    for g in G:
       if Poly(g,*vars).total_degree()==1:linear.append(g);continue
       _,F=factor_list(g,*vars)
       if len(F)>1 or (F and F[0][1]>1):
          sub=[u for u,k in F]
          split.append((max(Poly(u,*vars).total_degree() for u in sub),len(sub),sub))
    if linear:
       v=linear[0];u=next(t for t in vars if t in v.free_symbols)
       c=Poly(v,u).nth(1);sol=-Poly(v,u).nth(0)/c
       val={k:v.subs(u,sol).expand() for k,v in subs.items()};val[u]=sol
       run([z.subs(u,sol).expand() for z in G if z!=v],[t for t in vars if t!=u],val);return
    if split:
       _,_,gs=min(split,key=lambda q:q[:2])
       for gg in gs:run([*G,gg],vars,subs)
       return
    if G.is_zero_dimensional:
       L=groebner(list(G),*vars,domain='QQ',order='lex')
       if list(L)!=list(G):
           for u in reversed(vars):
             candidates=[z for z in L if z.free_symbols=={u}]
             if not candidates:continue
             _,base=factor_list(candidates[0],u)
             if len(base)>1 or any(k>1 or Poly(z,u).degree()==1 for z,k in base):
                 for z,k in base:run([*G,z],vars,subs)
                 return
    part.append(dict(tags='residual',vars=list(map(str,vars)),subs={str(k):str(v) for k,v in subs.items()},groebner=list(map(str,G))))
  run(es,list(x),{})
  return part,stats[0]


O={}
for ix,r in enumerate(J):
 ids=r['ids'];goal=r['goal'];
 if tuple(ids) in excluded or (a.only!='*' and str(ix) not in a.only.split(',')):continue
 W=[terms[ids,j,:].T for j in range(3)];sel=[pp(nmod_mat(V.T.tolist(),p).rref()[0]) for V in W];W=[V[k,:] for V,k in zip(W,sel)];L=[]
 for m in sorted(range(3),key=lambda j:-W[j].shape[0]):
  if a.mode is not None and m!=a.mode:continue
  A,B,C=[W[(j+m)%3] for j in range(3)];n,b,c=A.shape[0],B.shape[0],C.shape[0];k=a.rankcap+1 if a.rankcap is not None else goal-n+2
  if k>min(b,c) or k<2:continue
  S=list(combinations(range(len(ids)),k));I,B0=minors(B,k,S);J2,C0=minors(C,k,S)
  mon=list(combinations_with_replacement(range(n),k));no=[tuple(q.count(i) for i in range(n)) for q in mon]
  P0=np.asarray([coeff(A,s,no) for s in S],dtype=np.int64);G=((B0[:,None,:]*C0[None,:,:]).reshape(-1,len(S)))@P0;nmon=len(no)
  rr=pp(nmod_mat(G.T.tolist(),p).rref()[0]);G0=G[rr,:];xx=symbols('a:'+str(n));mmm=[prod(xx[j] for j in z) for z in mon];Gl=[sum(int(q)*m0 for q,m0 in zip(g,mmm) if q) for g in G0];out=[];D=[];clear=True
  for j in range(n):
   c0={xx[i]:int(i==j) for i in range(j+1)}
   vals=[Poly(g.xreplace(c0),*xx,domain='QQ').as_expr() if hasattr(g,'xreplace') else g for g in Gl]
   pp0,calls=classify(vals,xx[j+1:]);out.append(dict(j=j,strata=pp0,calls=calls))
   for q in pp0:
    if q['tags']!='linear':clear=False;continue
    s=Matrix([q['subs'].get(str(v),str(c0.get(v,v))) for v in xx]);u={symbols(v):0 for v in q['vars']}; D.extend([s.subs(u),*[s.diff(j0) for j0 in u]])
   print(ix,m,j,k,'branches',len(pp0),'clear',clear,'calls',calls,flush=True)
   ob=dict(ids=ids,mode=m,coordinates=sel,k=k,rank_span=Matrix.hstack(*D).rank() if D else 0,clear=clear,charts=out,minor_ids=rr)
   O[ix]=L+[ob];Path(a.out).write_text(json.dumps(O,indent=2))
   if not a.full and D and ob['rank_span']==n:break
  L.append(ob)
  if len(out)==n and clear and ob['rank_span']<n:print('proved',ix,m,flush=True);break
 O[ix]=L;Path(a.out).write_text(json.dumps(O,indent=2))
