"""Cross-check weighted structured-W color coverage without importing the SAT builder."""
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter
import re, json
from pathlib import Path
C=range(1,4); R4=range(4); R5=range(5)
PAIR=[[False]*4]+[[False]+[bool((u&v).bit_count()%2)for v in C]for u in C]
GL=[]
for p,q in permutations(C,2):
 M={1:p,2:q,3:p^q}
 N={v:next(w for w in C if all(PAIR[M[u]][w]==PAIR[u][v]for u in C))for v in C}
 GL.append((M,N))
def canonical(A,B,r,c):
 def move(S,G,k):
  return tuple(sorted(G[x]for x in S[:k]))+tuple(sorted(G[x]for x in S[k:]))
 return min((move(A,L,c),move(B,M,r))for L,M in GL)
def rows(n,m):
 return [a+b for a in combinations_with_replacement(C,m)for b in combinations_with_replacement(C,n-m)]
def rk(Z):
 M={}
 for x in Z:
  while x:
   k=x.bit_length()-1
   if k in M:x^=M[k]
   else:M[k]=x;break
 return len(M)
def fail(A,B,r,c,tight):
 for u,v in product(C,repeat=2):
  m,n=A.count(u),B.count(v)
  if not PAIR[u][v] and m*n>m+n:return True
 for I,J in product([P for k in (2,3,4)for P in combinations(R4,k)],[P for k in (2,3,4,5)for P in combinations(R5,k)]):
  U={A[i]for i in I};V={B[j]for j in J}
  if not all(PAIR[u][v]for u,v in product(U,V)):continue
  C0=sum(1<<i for i in I if i<c);R0=sum(1<<j for j in J if j<r)
  U0=[C0];V0=[R0]
  if tight:
   assert len(U)==1 or len(V)==1
   if len(U)==2:
    v0=next(iter(V));p=next(x for x in C if not PAIR[x][v0]);q=next(x for x in C if PAIR[p][x])
    U0.append(sum(1<<i for i in I if i<c and PAIR[A[i]][q]))
   if len(V)==2:
    u0=next(iter(U));q=next(x for x in C if not PAIR[x][u0]);p=next(x for x in C if PAIR[x][q])
    V0.append(sum(1<<j for j in J if j<r and PAIR[p][B[j]]))
   rr,cc=rk(U0),rk(V0)
   a=len(I)-rr;b=len(J)-cc
   s=min(a,b,C0.bit_count()-rr,R0.bit_count()-cc)
  else:
   a=len(I)-int(bool(C0))-(len(U)-1);b=len(J)-int(bool(R0))-(len(V)-1)
   s=min(a,b,C0.bit_count()-int(bool(C0)),R0.bit_count()-int(bool(R0)))
  l=a*b-s*(s+1)//2
  if l>3 or l==3 and (min(a,b),max(a,b)) in {(2,3),(3,3)}:return True
 return False
out=[]
for r,c in product(range(1,6),range(1,5)):
 p=Path(f'binary425-D226-uniform-parity-mask{r}-{c}-colored-quotient.log')
 if not p.exists() or 'done' not in p.read_text(): continue
 text=p.read_text()
 universe={canonical(a,b,r,c)for a in rows(4,c)for b in rows(5,r)}
 listed={}
 for l in text.splitlines():
  m=re.fullmatch(r'(\d+) \(([123, ]+)\) \(([123, ]+)\) (\d+)',l)
  if m:
   i,a,b,s=m.groups();a,b=(tuple(map(int,x.split(', ')))for x in (a,b))
   assert (a,b)==canonical(a,b,r,c)
   f=Path(f'binary425-D226-uniform-parity-mask-{(1<<r)-1}-{(1<<c)-1}-colored-quotient-{int(i):03}.solver.log')
   if s=='20':assert 's UNSATISFIABLE' in f.read_text()
   listed[a,b]=int(s)
 theoretical={q for q in universe if not fail(*q,r,c,False)}
 weighted={q for q in universe if not fail(*q,r,c,True)}
 assert set(listed)==theoretical
 assert weighted<=theoretical
 effective={k:v for k,v in listed.items() if k in weighted}
 row=dict(row_mask_weight=r,column_mask_weight=c,orbits=len(universe),solver_cases=len(listed),statuses=dict(Counter(listed.values())),stronger_color_cases=len(weighted),needed_statuses=dict(Counter(effective.values())))
 print(row,flush=True);out.append(row)
Path('binary425-D230-uniform-parity-audit.json').write_text(json.dumps(out,indent=2)+'\n')
