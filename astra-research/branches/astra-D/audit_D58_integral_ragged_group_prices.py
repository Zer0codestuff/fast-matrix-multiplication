"""Matched integral grouped regression over complete D51 Z two-level prior table."""
from collections import Counter,defaultdict
from itertools import combinations
from fractions import Fraction
from sys import argv
from pathlib import Path
import json,subprocess,time
from audit_D57_common_group_missing_axis_shear import certificates,Q,groups,S,D
N=48;p=Q[2]
G=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
def closure(A):
 c=''.join(f'{a} {b} {c} {x} 1\n'for (a,b,c),x in A.items())
 return {tuple(u[:3]):u[3]for u in json.loads(subprocess.check_output([str(D/'audit_E_close.run'),str(N),'pad','allranks'],input=c,text=True))}
A=dict(zip(G,map(int,(D/'audit_D51_integer-closure-two-level-cap48.txt').read_text().split()),strict=True))
for z in json.loads((D/'audit_D51_integer_multilevel_retarget_cap48_result.json').read_text())['improvements']:
 q=tuple(z['shape']);A[q]=min(A[q],z['new'])
A=closure(A);base=A.copy();shape=lambda x:tuple(sorted(x));P=[]
for a in range(1,N//2+1):
 for b in range(1,N//4+1):
  for n in range(7,N+1):
   x=shape((2*a,4*b,n));L=n//7;r=n%7;P.append((a,b,n,x,L,r))
T,n=certificates();C={};U={}
for r in range(p):
 h=[sum(1<<j for j in c)for c in combinations(range(p),r)];L={};LC={}
 for (X,Y),(i,j,q) in T.items():
  if Fraction(q).denominator!=1:continue # actual outer transformation must remain over Z
  for z in h:
   m=[bool(x&z and y&z)for x,y in zip(X,Y)];t=Counter(m[a]+m[b]for a,b in groups);k=tuple(t[i]for i in range(3));L.setdefault(k,(i,j,str(q),z))
   if not q:LC.setdefault(k,(i,j,str(q),z))
 C[r]=L;U[r]=LC
def choose(a,b,n0,coef,Z):
 prices=[Z[shape((a,b,2*n0+i))]for i in range(3)];return min((sum(i*j for i,j in zip(K,prices)),K,g,prices)for K,g in coef.items())

def loop(A,mode):
 seen={};rounds=[]
 for i in range(10):
  B=A.copy();W={}
  for a,b,n,x,L,r in P:
   if not mode and r:continue
   rank,K,g,prices=choose(a,b,L,C[r]if mode else U[r],A)
   if rank<B[x]:
    p0=choose(a,b,L,U[r],A)[0] if mode else rank
    B[x]=rank;W[x]=dict(shape=x,orientation=(2*a,4*b,n),base=A[x],rank=rank,coordinate_only=p0,source=S['file'],leaf_histogram=[((a,b,2*L+i),t,prices[i])for i,t in enumerate(K)if t],shear_and_wide_mask=g)
  rounds.append(dict(round=i+1,direct=len(W)))
  print('mode',mode,rounds[-1],flush=True)
  if not W:break
  seen.update(W);A=closure(B)
 else:raise RuntimeError('fixed point not reached')
 return A,seen,rounds
if __name__=='__main__':
 t=time.time();B,hom,h0=loop(A,False);C0,rag,h1=loop(B,True)
 out=dict(scope='cap48 D51 Z-only matched ordinary and all-width two-level prior, one exact integral Perminov-46 common-A source, all literal uniform A/B widths and every balanced ragged C width allocation; all cancelling integral one-shears plus coordinate masks; both sides ordinary/repricing fixed point',source=S['file'],raw_cases=len(P),profile_counts={k:(len(U[k]),len(C[k]))for k in U},homogeneous_rounds=h0,ragged_rounds=h1,homogeneous_direct=len(hom),ragged_direct=len(rag),homogeneous_closed=sum(B[q]<base[q]for q in B),ragged_closed=sum(C0[q]<B[q]for q in B),cases=sorted(rag.values(),key=lambda z:-(B[tuple(z['shape'])]-z['rank'])),elapsed=time.time()-t)
 print({k:v if k!='cases'else v[:6]for k,v in out.items()},flush=True)
 (D/'audit_D58_integral_ragged_group_prices_result.json').write_text(json.dumps(out,indent=2)+'\n')
