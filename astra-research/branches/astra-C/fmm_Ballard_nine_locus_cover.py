"""Common correction support obstruction from the complete lowrank slice locus."""
from pathlib import Path
from itertools import product
from sympy import Matrix, symbols, Rational, Poly
from fmm_ballard_standard_cyclic_two_fixed import seed
import json,argparse
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--only',default='*');a=P.parse_args()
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
 best=(len(low),None)
 for l,r in states:
    s0=low;used=[]
    for j,(z,ll,rr) in enumerate(E):
        if contain(ll,l,b) and contain(rr,r,c):
            s0=stack(s0,z,n);used.append(j)
    if len(s0)>best[0]:best=(len(s0),(l,r,used))
 def out(z):
    if isinstance(z,(list,tuple)):return list(map(out,z))
    return str(z)
 ans=dict(case=int(ix),ids=ids,mode=m,coords=n,extra=d,max_eligible_span=best[0],components=len(S),effective_components=len(E),intersection_states=len(K),low_span=len(low),closed=best[0]<n,hi=D1,lo=lo,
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
