#!/usr/bin/env python3
"""Check parameter-eliminated polynomial identities for all recorded slot supports."""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys,json
P=Path(__file__).resolve().parent
S={'__file__':str(P/'strassen_nested_five_parameter_integral_linear_cycles.py')}
exec(compile(Path(S['__file__']).read_text().split('Rows=[];Labels=[];C=[]')[0],S['__file__'],'exec'),S)
labels=S['PATTERNS'];M=S['M'];den2=S['den2'];fmpq=S['fmpq'];v2=S['v2'];zz=S['zz'];ctx=S['ctx']
F=Path(sys.argv[1]);D=json.load(F.open());C=D['certificates'];certs=set();rows=[];gens=dict(zip("stuw",ctx.gens()[:4]))
def slotbits(i,j):return (1<<i)|(1<<j) if i>=0 else 0
@lru_cache(None)
def direct(i,j,k):
 if i<0:
  assert (i,j,k)==(-1,-1,-1)
  return den2
 if k=='single':paths=[[(m,i) for m in range(3)]]
 else:paths=[[(a,(i,j)[b]) for a,b in l] for l in labels[k]]
 N=ctx.constant(1)
 for path in paths:
  u=zz;ln=len(path)
  for ix in product(range(4),repeat=ln):
   z=ctx.constant(1)
   for t,(m,i) in enumerate(path):
    x=M[m][i][4*ix[t]+ix[(t+1)%ln]]
    if not x:break
    z*=x
   else:u+=z
  N*=u
 return N*S['den'] if k=='single' else N
for row in C:
 (n,a),(m,b)=row['target_names'];assert n==m and a in (-1,1) and b==0
 R=[];sub=[]
 S0=0
 for Q in row['proof_contractions']:
  r=zz;V=0
  for i,j,k,c in Q:
   z=fmpq(c);assert v2(z)>=0
   V|=slotbits(i,j);r+=z*direct(i,j,k)
  S0|=V;sub.append(V)
  R.append(r)
 assert S0==row['support'] and not S0&row['assumed_bad']
 X,Y=R;assert not X*(X-den2)*Y+a*(2*X-den2)*den2*den2
 x=8*gens[n]
 assert 2*X==(1+a*x)*den2 and Y*(x*x-1)==(-4*x)*den2
 assert sub[0] and sub[1]
 certs.add(S0);rows.append(("stuw".index(n),*sub))

A0=json.load(open(sys.argv[2]))['extra']
seed=json.load(open(sys.argv[3]))
B0=json.load(open(sys.argv[4]))['extra'] if len(sys.argv)>4 else []
Rextra=A0+seed+B0
assert all(any(i=="stuw".index(nm) for i,a,b in rows) for nm in 'stuw')
singles=[(i,0,a) for i,a,b in rows]+[(i,1,b) for i,a,b in rows]
for E0 in Rextra:
 n,a=E0['target'];assert n in 'stuw' and a in (-2,-1,0,1,2);u='stuw'.index(n)
 H=0;T=zz
 for i,j,k,c in E0['proof']:
  z=fmpq(c);assert v2(z)>=0
  H|=slotbits(i,j);T+=z*direct(i,j,k)
 assert H==E0['support'] and H and not H&E0.get('assumed_bad',0)
 x=8*gens[n]
 if abs(a)==1:assert 2*T==(1+a*x)*den2
 elif a==0:assert T*(x*x-1)==(-4*x)*den2
 else:assert T*(x-a//2)==2*den2
 singles.append((u,1 if a==0 else 0 if abs(a)==1 else a,H))

def bits(x):
 while x:t=x&-x;yield t.bit_length()-1;x^=t
def lb(a):
 m=0;n=0
 for x in a:
  if not x&m:m|=x;n+=1
 return n
def proof(Z):
 E=[]
 for x in sorted(set(Z),key=lambda p:(p.bit_count(),p)):
  if not any(t&x==t for t in E):E.append(x)
 @lru_cache(None)
 def hit(A,n):
  if not A:return 0
  if n==0 or lb(A)>n:return -1
  for j in sorted(bits(A[0]),key=lambda j:-sum(x>>j&1 for x in A)):
   v=hit(tuple(z for z in A if not z>>j&1),n-1)
   if v>=0:return v|(1<<j)
  return -1
 for k in range(49):
  z=hit(tuple(E),k)
  if z>=0:return k,z,E,hit.cache_info().currsize
 assert False
import subprocess
K=int(sys.argv[5]) if len(sys.argv)>5 else 16
assert K>0
res=[]
def relevant(t,s):
 if t==0:return s==0
 if t==1:return s in (1,-2)
 return s in (1,2)
for j in range(81):
 phase=[(j//3**i)%3 for i in range(4)]
 z=[h for i,s,h in singles if relevant(phase[i],s)]
 M=sorted(set(z),key=lambda p:(p.bit_count(),p))
 U=[]
 for h in M:
  if not any(t&h==t for t in U):U.append(h)
 k=K
 may,w,n,v=map(int,subprocess.run([str(P/'strassen_nested_five_parameter_hitting.run')],input=' '.join(map(str,(K-1,*U)))+'\n',text=True,check=True,capture_output=True).stdout.split())
 assert n==len(U)
 if may:assert w.bit_count()<=K-1 and all(w&u for u in U);k=w.bit_count()
 print('regime',j,phase,'bound',K if not may else 'FAILED','minimal supports',n,'nodes',v,flush=True)
 res.append((j,k,w,U,v))
m=min(v[1] for v in res);assert m==K
print('regime-uniform bound',m,'certificates',len(C),'distinct contractions',direct.cache_info().currsize,flush=True)
(P/f'strassen_nested_five_parameter_closure_mod4_bounded_verify_{len(C)}plus{len(A0)}plus{len(seed)}plus{len(B0)}_m0.json').write_text(json.dumps({'certificates':len(C),'adaptive_extra':len(Rextra),'regime_minima':res,'uniform':m,'verified_distinct_contractions':direct.cache_info().currsize},indent=1)+chr(10))
