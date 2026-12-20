#!/usr/bin/env python3
"""A 2-integral linear-combination search for a globally fractional constant on B's 5D chart."""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys,json,time
from flint import fmpq,fmpq_mpoly_ctx
P=Path(__file__).resolve().parent
K=P.parent.parent/'rank48-public'; B=P.parent.parent.parent/'astra-B';sys.path.insert(0,str(K))
from fractional_term_graph import PATTERNS
D=json.load(open(B/'DPS48-FIVE-PARAMETER-CHART-EXACT.json'));assert D['dimension']==5 and not any(D['commutation_failures_by_C_coordinate'])
L=set(json.load(open(B/'DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json'))['partial_slots'])
PS=[[[fmpq(v) for v in R] for R in Q] for Q in json.load(open(B/'DPS48-F37-PROJECTOR-SURFACE-EXACT.json'))['projectors']]
ctx=fmpq_mpoly_ctx.get(('s','t','u','w','v'))
v=ctx.from_dict({(0,0,0,0,1):fmpq(1)});zz=ctx.constant(0)
def load(R):
 return ctx.from_dict({(*p,0):fmpq(c) for *p,c in R})
def app(M,V):return [sum((a*b for a,b in zip(u,V) if a and b),zz) for u in M]
A,B0,C=[[[load(f) for f in Q] for Q in X] for X in D['numerators']]
for i in range(48):
 if i in L:
  A[i]=[v*x+(1-v)*y for x,y in zip(A[i],app(PS[0],A[i]))]
  B0[i]=[x+(v-1)*y for x,y in zip(B0[i],app(PS[1],B0[i]))]
 else:A[i]=[v*x for x in A[i]]
 C[i]=[C[i][4*(j%4)+j//4] for j in range(16)]
M=(A,B0,C);den=load(D['denominator'])*v;den2=den*den
E=[(i,j,w,h) for i,j,w,h in next(r for r in json.load(open(P/'strassen_nested_robust_fractionality_gap_m0.json')) if r[0]=='4x4x4_48_201')[-1]]
def oi(q):n=abs(int(q));return (n&-n).bit_length()-1
def v2(x):return oi(x.numerator)-oi(x.denominator) if x else 1000000000
@lru_cache(None)
def tr(seq):
 m,i=seq[0];A=M[m][i]
 for m,i in seq[1:]:
  B=M[m][i];A=[sum((A[4*j+k]*B[4*k+l] for k in range(4) if A[4*j+k] and B[4*k+l]),zz) for j,l in product(range(4),repeat=2)]
 return sum((A[5*j] for j in range(4)),zz)
@lru_cache(None)
def num(i,j,h):
 if h=='single':return tr(tuple((k,i) for k in range(3)))*den
 R=ctx.constant(1)
 for seq in PATTERNS[h]:R*=tr(tuple((k,(i,j)[t]) for k,t in seq))
 return R
def at0(X):return X(0,0,0,0,1)
origin=at0(den2);assert origin
Rows=[];Labels=[];C=[]
flag=__name__=='__main__'
cert=None
opts=sys.argv[1] if len(sys.argv)>1 else 'baseline'
if opts=='allpairs':
    from itertools import combinations_with_replacement
    ref={(i,j,h):fmpq(w) for i,j,w,h in E}
    candidates=[(i,j,h) for i,j in combinations_with_replacement(range(48),2) for h in (range(8) if i!=j else ('single',*range(8)))]
else:
    ref={(i,j,h):fmpq(w) for i,j,w,h in E}
    candidates=[(i,j,q) for i,j,w,h in E for q in ([h] if h=='single' or opts=='baseline' else range(8))]
for it,(i,j,q) in enumerate(candidates):
  N=num(i,j,q);r=at0(N)/origin
  if (i,j,q) in ref:assert r==ref[i,j,q],(i,j,q,r,ref[i,j,q])
  if not N:continue
  if not r and opts=='baseline':continue
  W=N-r*den2
  if not W and v2(r)<0:print('constant witness',i,j,q,r,flush=True)
  W={k:a for k,a in W.to_dict().items() if a}
  if W:
   c=len(Labels);Rows.append(W);C.append(r);Labels.append((i,j,q,str(r)))
  if it%1000==0:print('rows',len(Rows),'scanned',it,'/',len(candidates),flush=True)
print('built',len(Rows),'polynomial fluctuations',len(set().union(*(set(W) for W in Rows))),flush=True)
# First avoid fill-in: group exactly proportional nonzero fluctuations.
Sig={}
def test(i,j,a,b):
 r=a*C[i]+b*C[j]
 if v2(a)>=0 and v2(b)>=0 and v2(r)<0:return (r,{i:a,j:b})
for i,W in enumerate(Rows):
 h=min(W);b=W[h];sig=tuple(sorted((u,str(v/b)) for u,v in W.items()))
 if sig in Sig:
  for j,a in Sig[sig]:
   # Ri/b == Rj/a.  Scale the combination to have one unit coefficient.
   g=test(i,j,fmpq(1),-b/a) if v2(b)>=v2(a) else test(i,j,a/b,fmpq(-1))
   if g:
    cert=g;break
 if cert:break
 Sig.setdefault(sig,[]).append((i,b))
if cert is None:
 Pivot=[]
 print('no 2-row certificate, beginning exact 2-local echelon',flush=True)
 active=set(range(len(Rows)));R=[W.copy() for W in Rows];T=[{i:fmpq(1)} for i in active];C0=C[:];cols={}
 def replace(i,old,new):
  for u in old-new:cols[u].discard(i)
  for u in new-old:cols.setdefault(u,set()).add(i)
 def plus(a,b,t):
  Q=a.copy()
  for u,v in b.items():
   r=Q.get(u,fmpq(0))+t*v
   if r:Q[u]=r
   elif u in Q:del Q[u]
  return Q
 for i in active:replace(i,set(),set(R[i]))
 r=0
 while active and cert is None:
  f=[(len(v),u) for u,v in cols.items() if v]
  if not f:break
  _,u=min(f);Q=cols[u].copy()
  i=min(Q,key=lambda i:(v2(R[i][u]),len(R[i]),i));pivot=R[i][u]
  N=ctx.from_dict(R[i])+C0[i]*den2
  gg=N.gcd(den2);Nr=N//gg;Dr=den2//gg
  print('pivot',r,Labels[i],len(T[i]),Nr.factor(),Dr.factor(),flush=True)
  Pivot.append({'labels':[(Labels[k],str(c)) for k,c in sorted(T[i].items())],'num':[[*map(int,u),str(v)] for u,v in Nr.to_dict().items()],'den':[[*map(int,u),str(v)] for u,v in Dr.to_dict().items()]})
  active.remove(i);replace(i,set(R[i]),set())
  for j in Q-{i}:
   c=R[j][u]/pivot;assert v2(c)>=0
   A=plus(R[j],R[i],-c);replace(j,set(R[j]),set(A));R[j]=A
   C0[j]-=c*C0[i];T[j]=plus(T[j],T[i],-c)
   if not A:
    active.remove(j)
    if v2(C0[j])<0:cert=C0[j],T[j];break
  r+=1
  if r%32==0:print('2-local pivots',r,'columns',sum(bool(v) for v in cols.values()),'active',len(active),flush=True)
 print('2-local elimination',r,'pivots',flush=True)
if cert:
 r,T=cert;assert v2(r)<0 and all(v2(c)>=0 for c in T.values())
 R=zz
 for i,c in T.items():
  g,h,k,_=Labels[i];R+=c*num(g,h,k)
 assert R==r*den2
 A={'value':str(r),'terms':[(*Labels[i],str(c)) for i,c in sorted(T.items())],'count':len(T),'program':opts}
else:A={'value':None,'rows':len(Rows),'program':opts,'pivots':Pivot}
print(A,flush=True)
Path(P/f'strassen_nested_five_parameter_integral_linear_cycles_{opts}_m0.json').write_text(json.dumps(A,indent=1)+'\n')
