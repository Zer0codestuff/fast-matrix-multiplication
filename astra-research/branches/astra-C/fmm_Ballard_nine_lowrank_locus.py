"""Exact projective strata for low-rank slice loci of the remaining Ballard nines."""
from pathlib import Path
from itertools import product,combinations,permutations,combinations_with_replacement
from math import factorial
from sympy import symbols,Poly, groebner, Matrix, factor_list, Rational
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse, numpy as np,json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--bound',type=int);P.add_argument('--only',default='*');P.add_argument('--modes',type=int,default=3);P.add_argument('--cap',type=int,default=80)
a=P.parse_args()
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
 for w in range(3):
  for v in uu:terms.append([v[(j-w)%3].tolist() for j in range(3)])
terms=np.asarray(terms,dtype=np.int64)
C=json.loads(Path('C-FMM-362-Ballard-nine-verified-coverage.json').read_text())
helper=Path('fmm_Ballard_lowrank_span_power_fast.py').read_text()
exec('p=65521\ndef piv('+helper.split('def piv(')[1].split('def candidates')[0])
exec('def determinant_coeffs('+helper.split('def determinant_coeffs(')[1].split('O=[];tries=0')[0])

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
for ix,ids in C['case_ids'].items():
 if a.only!='*' and ix not in a.only.split(','):continue
 W=[terms[ids,m,:].T for m in range(3)]
 sel=[[j for j,k in piv(V.T)[1]] for V in W];W=[V[I,:] for V,I in zip(W,sel)]
 oo=[]
 for m in sorted(range(3),key=lambda j:-W[j].shape[0])[:a.modes]:
    A,B,C1=[W[(m+j)%3] for j in range(3)];n,b,c=A.shape[0],B.shape[0],C1.shape[0]
    k=(a.bound+1) if a.bound is not None else (10-n)
    if not 2<=k<=min(b,c,4):continue
    M=np.einsum('ir,jr,kr->jki',A,B,C1)
    G,mons,locs=determinant_coeffs(M,k)
    good=piv(G)[1];idx=[j for _,j in good];G0=G[idx]
    xx=symbols('a:'+str(n));mmm=[prod for prod in (np.prod([xx[j] for j in z]) for z in mons)]
    Gl=[sum(int(q)*m0 for q,m0 in zip(g,mmm) if q) for g in G0]
    out=[]
    for j in range(n):
       c0={xx[i]:int(i==j) for i in range(j+1)}
       eqs=[q.xreplace(c0).expand() if hasattr(q,'xreplace') else q for q in Gl]
       eqs=[Poly(q,*xx,domain='QQ').as_expr() for q in eqs]
       pp,calls=classify(eqs,xx[j+1:])
       out.append(dict(first_nonzero=j,components=pp,calls=calls))
       print(ix,m,j,'components',len(pp),'residual',sum(z['tags']!='linear' for z in pp),'calls',calls,flush=True)
    oo.append(dict(mode=m,coords=n,minor_size=k,projection_rows=[sel[(m+j)%3] for j in range(3)],
                   independent_minor_indices=[int(q) for q in idx],strata=out))
 O[ix]=dict(ids=ids,modes=oo);Path(a.out).write_text(json.dumps(O,indent=2))
