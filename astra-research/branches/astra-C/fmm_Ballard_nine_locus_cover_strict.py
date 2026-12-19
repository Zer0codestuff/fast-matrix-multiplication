"""Common correction support obstruction from the complete lowrank slice locus."""
from pathlib import Path
from itertools import product
from sympy import Matrix, symbols, Rational, Poly, groebner, factor_list
from itertools import combinations
from fmm_ballard_standard_cyclic_two_fixed import seed
import json,argparse
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--cap',type=int,default=80);P.add_argument('--only',default='*');a=P.parse_args()
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
 for w in range(3):
  for v in uu:terms.append([v[(j-w)%3].tolist() for j in range(3)])
def load(f):
 p=Path(f);return json.loads(p.read_text()) if p.exists() else {}
highs=[(f,load(f)) for f in ['C-FMM-365-Ballard-nine-lowrank-locus.json','C-FMM-368-Ballard-nine-rankthree-locus-alt.json']]
lows=[(f,load(f)) for f in ['C-FMM-366-Ballard-nine-rankone-locus.json','C-FMM-367-Ballard-nine-ranktwo-locus.json']]
C=load('C-FMM-362-Ballard-nine-verified-coverage.json')
def row(A):
 r,_=A.rref()
 return tuple(tuple(r[i,j] for j in range(A.cols)) for i in range(A.rows) if any(r[i,j] for j in range(A.cols)))
def mat(A,d):
 return Matrix(A) if A else Matrix.zeros(0,d)
def stack(A,B,d):
 return row(mat(A+B,d))
def contain(A,B,d):return len(stack(A,B,d))==len(A)
def intersect(A,B,d):
 ab=mat(A,d).nullspace()+mat(B,d).nullspace()
 R=Matrix.hstack(*ab).T if ab else Matrix.zeros(0,d)
 W=R.nullspace()
 return row(Matrix.hstack(*W).T) if W else ()
def make_terms(ids,m,meta):
 W=[]
 for j in range(3):
    V=Matrix([terms[t][(m+j)%3] for t in ids]).T
    pos=list(V.T.rref()[1]);W.append(V[pos,:])
 if meta and len(meta[0])==W[0].rows:assert [list(q) for q in meta]==[list(Matrix([terms[t][(m+j)%3] for t in ids]).rref()[1]) for j in range(3)]
 return W
def get_spaces(D):
 n=D['coords'];x=symbols('a:'+str(n));Q=set()
 for r in D['strata']:
    p=r['first_nonzero'];start={x[i]:int(i==p) for i in range(p+1)}
    for t in r['components']:
       if t['tags']!='linear':return None
       V=[symbols(z) for z in t['vars']];subs=start|{symbols(k):Poly(v,*x).as_expr() for k,v in t['subs'].items()}
       z=Matrix([subs.get(u,u) for u in x])
       base=tuple(z.subs({v:0 for v in V}));l=[tuple(z.diff(v)) for v in V]
       Q.add(row(Matrix([base]+l)))
 return tuple(sorted(S for S in Q if not any(T!=S and contain(T,S,n) for T in Q)))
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

def projected_span(z,li,ri,b,c,n,slice):
    X=symbols('a:'+str(len(z)))
    A=sum((x*slice(w) for x,w in zip(X,z)),Matrix.zeros(b,c))
    eq=[]
    W=mat(li,b).nullspace()
    V=mat(ri,c).nullspace()
    MM=[]
    if W:MM.append(Matrix.hstack(*W).T*A)
    if V:MM.append(A*Matrix.hstack(*V))
    for M in MM:
       for i,j in combinations(range(M.rows),2):
          for k,l in combinations(range(M.cols),2):
             p=(M[i,k]*M[j,l]-M[i,l]*M[j,k]).expand()
             if p!=0: eq.append(p)
    if not eq:return z
    out=[]
    for i in range(len(X)):
        var=X[i+1:];sub={X[j]:int(j==i) for j in range(i+1)}
        eqs=[q.xreplace(sub).expand() for q in eq]
        if any(q.is_number and q!=0 for q in eqs):continue
        parts,_=classify(eqs,var)
        for t in parts:
            V=[symbols(v) for v in t['vars']];subs=sub|{symbols(k):Poly(v,*X).as_expr() for k,v in t['subs'].items()}
            U=Matrix([subs.get(u,u) for u in X])
            # All retained substitutions are affine-linear. Ignore residual equations safely.
            base=tuple(U.subs({v:0 for v in V}));l=[tuple(U.diff(v)) for v in V]
            for w in [base]+l:out.append(tuple(Matrix([w])*Matrix(z)))
    return row(Matrix(out)) if out else ()

def attempt(ix,ids,hi,D1,lo,D0):
 m=hi['mode'];n=hi['coords'];s=9-n # rank 8 = n+s-1
 d=s-1
 if hi['minor_size']!=s+1 or D0['minor_size']!=s:return
 S=get_spaces(hi);T=get_spaces(D0)
 if S is None or T is None:return
 A,B,C1=make_terms(ids,m,hi['projection_rows']);assert A.rows==n
 b,c=B.rows,C1.rows
 def slice(v):return B*Matrix.diag(*list(Matrix([v])*A))*C1.T
 low=()
 for t in T:low=stack(low,t,n)
 E=[]
 for z in S:
    if contain(low,z,n):continue
    M=[slice(v) for v in z]
    l=row(Matrix.hstack(*M).T);r=row(Matrix.vstack(*M))
    if len(l)<d or len(r)<d:continue
    E.append((z,l,r))
 states=[(row(Matrix.eye(b)),row(Matrix.eye(c)))];K=set(states)
 for z,l,r in E:
    for y,t in list(states):
       u=intersect(l,y,b);v=intersect(r,t,c)
       if len(u)>=d and len(v)>=d and (u,v) not in K:
          states.append((u,v));K.add((u,v))
 coarse=len(low);best=(len(low),None);strict_states=0
 for l,r in states:
    s0=low;used=[]
    for j,(z,ll,rr) in enumerate(E):
        if contain(ll,l,b) and contain(rr,r,c):
            s0=stack(s0,z,n);used.append(j)
    coarse=max(coarse,len(s0))
    if len(s0)<n:
        if len(s0)>best[0]:best=(len(s0),(l,r,used))
        continue
    strict_states+=1
    s0=low
    for j in used:
        z,ll,rr=E[j]
        W=projected_span(z,l,r,b,c,n,slice)
        s0=stack(s0,W,n)
    if len(s0)>best[0]:best=(len(s0),(l,r,used))
 def out(z):
    if isinstance(z,(list,tuple)):return list(map(out,z))
    return str(z)
 ans=dict(case=int(ix),ids=ids,mode=m,coords=n,extra=d,max_eligible_span=best[0],coarse_span=coarse,strict_states=strict_states,components=len(S),effective_components=len(E),intersection_states=len(K),low_span=len(low),closed=best[0]<n,hi=D1,lo=lo,
          best_witness=out(best[1]) if best[1] else None)
 return ans
O=[]
for ix,ids in C['case_ids'].items():
 if a.only!='*' and ix not in a.only.split(','):continue
 for f,H in highs:
  for hi in H.get(ix,{}).get('modes',[]):
   for lo,L in lows:
    for low in L.get(ix,{}).get('modes',[]):
       if low['mode']!=hi['mode']:continue
       r=attempt(ix,ids,hi,f,lo,low)
       if not r:continue
       O.append(r);print(r,flush=True)
       Path(a.out).write_text(json.dumps(O,indent=2))
