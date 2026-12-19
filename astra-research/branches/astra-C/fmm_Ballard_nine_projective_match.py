"""Find exact rank-preserving projective equivalences after colored matroid sieve."""
from pathlib import Path
from itertools import permutations,combinations
from collections import Counter
from sympy import Matrix, Rational, factorint
from fmm_ballard_standard_cyclic_two_fixed import seed
import json
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
 for w in range(3):
  for v in uu:terms.append([v[(j-w)%3].tolist() for j in range(3)])
R=[]
for l in Path('C-FMM-364-Ballard-nine-projective-circuits.txt').read_text().splitlines():
 ids,*m,_=l.split('|');R.append((tuple(map(int,ids.split())),tuple(tuple(map(int,x.split())) for x in m)))
S=json.loads(Path('C-FMM-362-Ballard-nine-verified-coverage.json').read_text());F0={tuple(q):i for i,q in S['case_ids'].items()}
M={q:c for q,c in R}
def sig0(c):return tuple(tuple(sorted(i.bit_count() for i in d)) for d in c)
def incid(c,s):return tuple(tuple(sorted(i.bit_count() for i in d if i&s==s)) for d in c)
def matches(a,b):
 v=[incid(a,1<<i) for i in range(9)];w=[incid(b,1<<i) for i in range(9)]
 if Counter(v)!=Counter(w):return
 A={(i,j):incid(a,(1<<i)|(1<<j)) for i,j in combinations(range(9),2)}
 B={(i,j):incid(b,(1<<i)|(1<<j)) for i,j in combinations(range(9),2)}
 sets=[{j for j in range(9) if v[i]==w[j]} for i in range(9)]
 C={}
 def go():
    if len(C)==9:
       q=[C[i] for i in range(9)]
       if all({sum(1<<q[i] for i in range(9) if s>>i&1) for s in aa}==set(bb) for aa,bb in zip(a,b)):yield q
       return
    I=[]
    for i in range(9):
       if i in C:continue
       opts=sets[i]-set(C.values())
       opts={j for j in opts if all(A[tuple(sorted((i,ii)))]==B[tuple(sorted((j,jj)))] for ii,jj in C.items())}
       if not opts:return
       I.append((len(opts),i,opts))
    _,i,opts=min(I,key=lambda q:q[0])
    for j in sorted(opts):
       C[i]=j
       yield from go()
       C.pop(i)
 yield from go()
def scale(A,B,cs):
 links=[{} for _ in range(9)]
 for mask in cs:
    I=[i for i in range(9) if mask>>i&1]
    aa=A[:,I].nullspace();bb=B[:,I].nullspace()
    if len(aa)!=1 or len(bb)!=1:return
    if not all(aa[0]) or not all(bb[0]):return
    s0=[b/a for a,b in zip(aa[0],bb[0])]
    j=I[0]
    for i,t in zip(I[1:],s0[1:]):
       rat=t/s0[0]
       links[i][j]=(1/rat);links[j][i]=rat
 x=[None]*9;comps=[None]*9;k=0
 for i in range(9):
    if x[i] is not None:continue
    x[i]=Rational(1);comps[i]=k;Q=[i]
    while Q:
       z=Q.pop()
       for w,f in links[z].items():
          if x[w] is not None:
             if x[w]!=x[z]*f:return
             continue
          x[w]=x[z]*f;comps[w]=k;Q.append(w)
    k+=1
 J=list(A.rref()[1]);I=list(A[:,J].T.rref()[1]);W=A[I,J].inv()*A[I,:]
 if B[:,J]*Matrix.diag(*(x[i] for i in J))*W!=B*Matrix.diag(*x):return
 return x,comps,dict(pivot_columns=J,core_rows=I)

def solve(sc):
 rows=[(m,r) for m in range(3) for r in sorted(set(sc[m][1]))]
 Y=Matrix([[int(sc[m][1][i]==j) for m,j in rows] for i in range(9)])
 z=[1/(sc[0][0][i]*sc[1][0][i]*sc[2][0][i]) for i in range(9)]
 F=[]
 for v in z:
    a,b=factorint(abs(int(v.p))),factorint(int(v.q))
    F.append({p:a.get(p,0)-b.get(p,0) for p in a.keys()|b.keys()})
 primes=sorted(set().union(*(d.keys() for d in F)))
 vecs={}
 for tag,u in [(str(p),[d.get(p,0) for d in F]) for p in primes]+[('sign',[int(v<0) for v in z])]:
    b=Matrix(u)
    try:A,t=Y.gauss_jordan_solve(b)
    except ValueError:return
    v=A.subs({w:0 for w in t});assert Y*v==b
    vecs[tag]=list(map(str,v))
 return dict(components=rows,exponents=vecs)
out=[]
for ids,ii in F0.items():
 cs=M[ids];a0=sig0(cs);found=0;projective=0;checks=0
 for tar,tc0 in R:
    if tar in F0:continue
    tx=sig0(tc0)
    if sorted(tx)!=sorted(a0):continue
    for pm in permutations(range(3)):
       if tuple(tx[j] for j in pm)!=a0:continue
       tc=tuple(tc0[j] for j in pm)
       for pi in matches(cs,tc):
          checks+=1
          sc=[]
          for m in range(3):
             A=Matrix([terms[j][m] for j in ids]).T
             B=Matrix([terms[tar[j]][pm[m]] for j in pi]).T
             w=scale(A,B,cs[m])
             if w is None:break
             sc.append(w)
          if len(sc)!=3:continue
          projective+=1
          q=solve(sc)
          if q is None:continue
          r=dict(case=int(ii),ids=ids,verified_target=tar,mode_perm=pm,term_perm=pi,
                 scales=[list(map(str,w[0])) for w in sc],matroid_components=[w[1] for w in sc],basis=[w[2] for w in sc],multiplicative_proof=q)
          print('closed',r,flush=True)
          out.append(r);found+=1;break
       if found:break
    if found:break
 print('case',ii,'matches checked',checks,'projective',projective,'closed',found,flush=True)
 Path('C-FMM-364-Ballard-nine-projective-matches.json').write_text(json.dumps(out,indent=2))
