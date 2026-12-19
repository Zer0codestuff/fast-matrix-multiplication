"""Matched ordinary closure incl all older homogeneous grouped recipes; independent ragged tensor audit."""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
from fractions import Fraction
import json,subprocess,time
from audit_E_F03_common_factor import E,D,extract,profile
N=64;M=96
G=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
Q=[(a,b,c)for a in range(1,M+1)for b in range(a,M+1)for c in range(b,M+1)]
J=json.loads((E/'F03-OUTER-COMMON-GROUPING-cap96-mode0.json').read_text());Z=json.loads((E/'F06-RAGGED-VS-PUBLISHED-HOMOGENEOUS-cap64.json').read_text());TA={(32,57,64),(34,49,64)}
def close(A):
 c=''.join(f'{a} {b} {c} {x} 1\n'for (a,b,c),x in A.items())
 return {tuple(u[:3]):u[3]for u in json.loads(subprocess.check_output([str(D/'audit_E_close.run'),str(N),'pad','allranks'],input=c,text=True))}
A={q:r for q,r in zip(Q,map(int,(D/'audit_E_F03_strong_ungrouped_cap96.txt').read_text().split()),strict=True)if q[-1]<=N}
I=E/'F05-BROAD-UNGROUPED-TABLE-cap96.txt'
if I.exists():
 for q,r in zip(Q,map(int,I.read_text().split()),strict=True):
  if q in A:A[q]=min(A[q],r)
H=[]
for W in J['wins']:
 d=tuple(sorted(W['dims']));r=W['rank'];s=J['sources'][W['outer_id']];a=s['shape']
 if d[-1]>N:continue
 assert all(n%t==0 for n,t in zip(W['dims'],a));q=tuple(n//t for n,t in zip(W['dims'],a));e=Counter();seen=set()
 for j,g,k0,x in W['groups']:
   assert not seen.intersection(g);seen.update(g);h=list(q);h[(j+2)%3]*=len(g);assert h==k0
   e[tuple(sorted(h))]+=1
 e[tuple(sorted(q))]+=s['rank']-len(seen);e+=Counter();H.append((d,r,e))
A=close(A);ungrouped=A.copy();R=[]
for step in range(10):
 B=A.copy();U=set()
 for d,r,e in H:
  x=min(r,sum(A[h]*w for h,w in e.items()))
  if x<B[d]:B[d]=x;U.add(d)
 print(step,len(U),[(k,A[k])for k in sorted(TA)],flush=True);R.append(dict(round=step,improvements=len(U)))
 if not U:break
 A=close(B)
else:raise RuntimeError('homogeneous fixed point not reached')
def norm(B):
 t=B[min(B)];return tuple(sorted((k,Fraction(v,t))for k,v in B.items())),t
def toy(T,S,P):
 # Expand exact small truncated channels, dictionary keys use block coordinates plus local coordinates.
 K=profile(T,P);L=defaultdict(int);R=defaultdict(int)
 for i,j in S:
  X,Y=(T[s]for s in (i,j));a,u=norm(X[0]);b,v=norm(Y[0]);assert a==b;p,q=K[i],K[j];p0=max(p[0],q[0]);p1=max(p[1],q[1]);bs={};cs={};rows=[];off=0
  for l in (i,j):
   x,y,z=T[l];d0,d1,d2=K[l];m,sg=norm(x);assert m==a
   for c in range(d2):
    bs[off+c]=[(k,l0,w*sg)for (k,l0),w in y.items()if c<P[2][l0]]
    cs[off+c]=[(l0,h,w)for (l0,h),w in z.items()if c<P[2][l0]]
    rows.append((d0,d1,c))
   for e,f,g in product(*map(range,(d0,d1,d2))):
    U=[(k,w)for k,w in x.items()if e<P[0][k[0]]and f<P[1][k[1]]]
    V=[(k,w)for k,w in y.items()if f<P[1][k[0]]and g<P[2][k[1]]]
    W=[(k,w)for k,w in z.items()if g<P[2][k[0]]and e<P[0][k[1]]]
    for (s,r0),(t,r1),(w,r2)in product(U,V,W):L[(s,e,f),(t,f,g),(w,g,e)]+=r0*r1*r2
   off+=d2
  for e,f,kc in product(*map(range,(p0,p1,off))):
   d0,d1,c=rows[kc]
   if e>=d0 or f>=d1:continue # B is zero for f past trim; split output discards e past trim.
   U=[(k,w)for k,w in a if e<P[0][k[0]]and f<P[1][k[1]]]
   V=[((k,l0),w)for k,l0,w in bs[kc]if f<P[1][k]];W=[((l0,h),w)for l0,h,w in cs[kc]if e<P[0][h]]
   for (s,r0),(t,r1),(w,r2)in product(U,V,W):R[(s,e,f),(t,f,c),(w,c,e)]+=r0*r1*r2
 assert {k:v for k,v in L.items()if v}=={k:v for k,v in R.items()if v}
 return sum(map(bool,L.values()))
O=[]
for w in Z['largest']:
 k=tuple(sorted(w['dims']))
 if k not in TA:continue
 src=J['sources'][w['outer_id']];q=tuple(src['shape']);T,sha=extract(src['file'],q);P=[[l//j+int(i<l%j)for i in range(j)]for l,j in zip(w['dims'],q)];r=profile(T,P);seen=set();leaves=Counter()
 for j,g,h,v in w['groups']:
  assert j==0 and len(g)==2 and not seen.intersection(g);seen.update(g);i,j=g;U,V=r[i],r[j];assert h==[max(U[0],V[0]),max(U[1],V[1]),U[2]+V[2]]
  leaves[tuple(sorted(h))]+=1
 assert len(seen)==len(T)
 small=[[2+int(v>min(L))for v in L]for L in P]
 c=toy(T,[z[1]for z in w['groups']],small)
 n=sum(A[h]*t for h,t in leaves.items());O.append(dict(shape=k,old_original=w['prior_homogeneous_closure'],independent_ungrouped=ungrouped[k],matched_homogeneous=A[k],ragged_same_leaf=n,exact_recipe=w['rank'],outer_source=src['file'],outer_formula_sha256=sha,outer_equations=(q[0]*q[1]*q[2])**2,raw_partitions=P,toy_partitions=small,toy_nonzero_coefficient_rows=c,leaves=[(h,t,A[h])for h,t in leaves.items()]))
R0=dict(scope='E independent exact outer/group/ragged embedding, plus cap64 ordinary fixed point of strengthened cap96 ungrouped table with all 1,447 previously recorded homogeneous grouped recipes repriced at each iteration; optional F05 table explicitly reported',F05_included=I.exists(),homogeneous_direct_recipes=len(H),distinct_homogeneous_shapes=len({d for d,r,e in H}),rounds=R,results=O);print(R0,flush=True)
(D/'audit_E_F06_homogeneous_reclosed_result.json').write_text(json.dumps(R0,indent=2)+'\n')
