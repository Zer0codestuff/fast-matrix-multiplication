"""Reaudit common-correction exclusions without the original polynomial scan."""
from pathlib import Path
from itertools import product,combinations,permutations
from sympy import Matrix, Poly, Rational, symbols, groebner, factor_list
from fmm_ballard_standard_cyclic_two_fixed import seed
import json,argparse
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--only',default='*')
a=P.parse_args()
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
 for w in range(3):
  for v in uu:terms.append([v[(j-w)%3].tolist() for j in range(3)])
def load(f):return json.loads(Path(f).read_text())
source=load('C-FMM-370-Ballard-nine-locus-cover-strict.json')
C=load('C-FMM-362-Ballard-nine-verified-coverage.json')['case_ids']
S3='C-FMM-372-Ballard-nine-537-alt-locus.json';S1='C-FMM-373-Ballard-nine-537-alt-rankone.json'
if Path(S3).exists() and Path(S1).exists():
 H=load(S3).get('537',{}).get('modes',[]);L=load(S1).get('537',{}).get('modes',[])
 for m in set(q['mode'] for q in H)&set(q['mode'] for q in L):
    source.append(dict(case=537,mode=m,hi=S3,lo=S1,closed=True,ids=C['537'],coords=7,extra=1))
def expand_span(z):
    if not z:return Matrix.zeros(0,N)
    return Matrix(z)
def canon(A):
    if not A.rows:return Matrix.zeros(0,A.cols)
    R,J=A.rref();return R[:len(J),:]
def join(A,B):return canon(A.col_join(B))
def contains(A,B):return join(A,B).rows==A.rows
def perp(A):
    v=A.nullspace()
    return Matrix.hstack(*v).T if v else Matrix.zeros(0,A.cols)
def met(A,B):return canon(perp(perp(A).col_join(perp(B))))
def tup(A):return tuple(tuple(row) for row in A.tolist())
def get_A_bases(ids,m):
    W=[];rows=[]
    for j in range(3):
       V=Matrix([terms[t][(m+j)%3] for t in ids]).T
       row=list(V.T.rref()[1]);W.append(V[row,:]);rows.append(row)
    return W,rows
def minordet(M,I,J):
    k=len(I)
    return sum((-1)**sum(pi[i]>pi[j] for i,j in combinations(range(k),2))*
               prod(M[I[i],J[pi[i]]] for i in range(k)) for pi in permutations(range(k))).expand()
def prod(seq):
    v=1
    for z in seq:v*=z
    return v
def decompose(E,cur,vars,goal=None):
    """Emit affine spans by exact splitting, or prove containment in given linear spaces."""
    W=canon(Matrix([list(cur.subs({v:0 for v in vars}))]+[list(cur.diff(v)) for v in vars]))
    if goal is not None and any(contains(L,W) for L in goal):
       return []
    E=[u.expand() for u in E if u!=0]
    if any(t.is_number and t!=0 for t in E):return []
    if not E:
        if goal is not None:raise AssertionError(('uncovered affine component',cur,vars))
        return [W]
    assert vars
    polys=list(groebner(E,*vars,domain='QQ',order='grlex'))
    if polys==[1]:return []
    unary=sorted([u for u in polys if Poly(u,*vars).total_degree()==1],key=lambda t:(len(t.free_symbols),str(t)))
    if unary:
        u=unary[0];v=min(u.free_symbols,key=str);new=-Poly(u,v).nth(0)/Poly(u,v).nth(1)
        return decompose([t.subs(v,new) for t in polys if t!=u],cur.subs(v,new),[t for t in vars if t!=v],goal)
    split=[]
    for u in polys:
        _,R=factor_list(u,*vars)
        if len(R)>1 or R[0][1]>1:
            fs=[q for q,e in R];split.append((sum(Poly(q,*vars).total_degree()==1 for q in fs),len(fs),len(str(u)),fs))
    if split:
        fs=max(split,key=lambda q:(q[0],-q[1],-q[2]))[-1]
        O=[]
        for u in fs:O.extend(decompose([*polys,u],cur,vars,goal))
        return O
    if goal is not None:raise AssertionError(('unfactored audit case',cur,vars,polys))
    # It is safe to retain a nonlinear stratum's full affine ambient span.
    return [W]
def audit_locus(D,M,x):
    n=len(x);k=D['minor_size']
    ind=list(product(combinations(range(M.rows),k),combinations(range(M.cols),k)))
    ms=[minordet(M,*ind[j]) for j in D['independent_minor_indices']]
    O=[]
    for s in D['strata']:
       j=s['first_nonzero'];su={x[t]:int(t==j) for t in range(j+1)}
       W=[]
       for p in s['components']:
          assert p['tags']=='linear'
          v=[symbols(t) for t in p['vars']]
          q=su|{symbols(k):Poly(t,*x).as_expr() for k,t in p['subs'].items()}
          Q=Matrix([q.get(t,t) for t in x])
          W.append(canon(Matrix([list(Q.subs({t:0 for t in v}))]+[list(Q.diff(t)) for t in v])))
       decompose([t.xreplace(su) for t in ms],Matrix([su.get(t,t) for t in x]),list(x[j+1:]),W)
       O.extend(W)
    U={tup(A):A for A in O}
    return [A for A in U.values() if not any(B.rows>A.rows and contains(B,A) for B in U.values())]
def projected_span(z,li,ri,M,x):
    Y=symbols('y:'+str(z.rows));Xv=Matrix(Y).T*z
    A=M.xreplace(dict(zip(x,Xv)));R=[]
    for B in (perp(li)*A,A*perp(ri).T):
       for I,J in product(combinations(range(B.rows),2),combinations(range(B.cols),2)):
          q=minordet(B,I,J)
          if q!=0:R.append(q)
    if not R:return z
    out=Matrix.zeros(0,z.cols);v=Matrix(Xv).T
    for j in range(len(Y)):
        s={Y[t]:int(t==j) for t in range(j+1)}
        for U in decompose([f.xreplace(s) for f in R],v.xreplace(s),list(Y[j+1:])):
            out=join(out,U)
    return out
def audit_pair(rec):
    ids=rec['ids'];m=rec['mode'];ix=str(rec['case']);assert ids==C[ix]
    [A,B,C0],rows=get_A_bases(ids,m);N=A.rows;extra=8-N
    x=symbols('a:'+str(N));M=B*Matrix.diag(*list(Matrix(x).T*A))*C0.T
    assert Matrix([list(M.diff(v)) for v in x]).rank()==N
    hi=next(q for q in load(rec['hi'])[ix]['modes'] if q['mode']==m)
    lo=next(q for q in load(rec['lo'])[ix]['modes'] if q['mode']==m)
    assert hi['minor_size']==2+extra and lo['minor_size']==1+extra
    for d in (hi,lo):
        if [len(q) for q in d['projection_rows']]==[len(q) for q in rows]:
           assert d['projection_rows']==rows
    Hi=audit_locus(hi,M,x);Lo=audit_locus(lo,M,x);low=Matrix.zeros(0,N)
    for L in Lo:low=join(low,L)
    boxes=[]
    for Z in Hi:
       if contains(low,Z):continue
       matrices=[M.xreplace(dict(zip(x,z))) for z in Z.tolist()]
       l=canon(Matrix.hstack(*matrices).T);r=canon(Matrix.vstack(*matrices));boxes.append((Z,l,r))
    max_r=low.rows;coarse=low.rows;count=0;states=set()
    for k in range(len(boxes)+1):
     for J in combinations(range(len(boxes)),k):
       l,r=Matrix.eye(M.rows),Matrix.eye(M.cols)
       for j in J:
          l=met(l,boxes[j][1]);r=met(r,boxes[j][2])
          if l.rows<extra or r.rows<extra:break
       if l.rows<extra or r.rows<extra:continue
       sig=tup(l),tup(r)
       if sig in states:continue
       states.add(sig)
       J0=[i for i,(Z,ll,rr) in enumerate(boxes) if contains(ll,l) and contains(rr,r)]
       z0=low
       for j in J0:z0=join(z0,boxes[j][0])
       coarse=max(coarse,z0.rows)
       if z0.rows==N:
          count+=1;z0=low
          for j in J0:z0=join(z0,projected_span(boxes[j][0],l,r,M,x))
       max_r=max(max_r,z0.rows)
    return dict(case=int(ix),ids=ids,mode=m,coords=N,locus_spaces=[len(Lo),len(Hi)],states=len(states),strict_states=count,
                max_eligible_span=max_r,coarse_span=coarse,rank9_proved=max_r<N)
O=[]
for rr in source:
 if not rr['closed'] or (a.only!='*' and str(rr['case']) not in a.only.split(',')):continue
 res=audit_pair(rr);O.append(res);print(res,flush=True)
 Path(a.out).write_text(json.dumps(O,indent=2))
