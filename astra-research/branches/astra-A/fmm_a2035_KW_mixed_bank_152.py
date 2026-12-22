"""A2035: fixed mixed rank-one dyad dictionaries over F2, exact optimization."""
from pathlib import Path
from itertools import product
from collections import Counter
import json,time,math,sys
import z3
from fmm_a2027_KW_nonuniform_sections import dyad,nullspace,components,tensor
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1992_KW_rank153_F2_mod4_audit import inds
from fmm_a2028_KW_optimal_free_bank import solve
from fractions import Fraction


def pack(v):return sum((int(x)%2)<<j for j,x in enumerate(v))
def load():
 F=[]
 for p0 in ['FMM-A1538-inner-sequential-v2-3-r153.json','FMM-A1538-inner-sequential-v2-2-r153.json','FMM-A1457-full-r153-core-variant-0.json']:
  _,V=read(p0);F.append((p0,list(map(enc,V))))
 for p in ['FMM-A1993-KW-153-fixed-support-lift-result-TERNARY-EXACT-0.json','FMM-A2031-KW-153-new-ternary-lift-result-TERNARY-EXACT-0.json']:
  T=json.load(open(p));F.append((p,[list(map(pack,x))for x in zip(*(T[k]for k in 'uvw'))]))
 p0='FMM-A2030-KW-free-bank-r154-exact-Q.json';T=json.load(open(p0))['terms'];V=[list(map(pack,[list(map(Fraction,x))for x in t]))for t in T]
 for t in V:t[2]=sum(((t[2]>>(6*i+j))&1)<<(6*j+i)for i,j in product(range(6),repeat=2))
 F.append((p0,V))
 P0={ (6*i+j,6*j+k):1<<(6*k+i)for i,j,k in product(range(6),repeat=3)}
 for p,V in F:assert tensor(V,6,6,6)==P0
 return F
def current_width(T,g,I):
 return sum(bool(T[i][g])for i in I)
def block_opt(I,K,T,h,mode,seconds):
 local_count=len(K)
 J={i:sum((k>>i&1)<<j for j,k in enumerate(K))for i in I}
 H=Counter((J[i],T[i][h])for i in I)
 assert all(x for x,y in H)
 if mode=='exact':
  r=solve(I,K,T,h)
  return [r['removed'],0,'full-basis']if r else [None,None,'deferred']
 R=z3.Solver()
 f=[z3.BitVec(f'k{j}',36)for j in range(len(K))]
 P=[];S={}
 for (x,y),w in H.items():
  F=S.get(x)
  if F is None:
   F=z3.BitVecVal(0,36)
   for i in inds(x):F=F^f[i]
   S[x]=F
  P.append((F==y,w))
 lower=len(I)-current_width(T,h,I);upper=sum(max(w for (x0,y),w in H.items()if x==x0)for x in S)
 best=None;start=time.monotonic();zcount=0;last=lower
 for q in range(lower+1,upper+1):
  ms=int(1000*(seconds-(time.monotonic()-start)))
  if ms<=0:return [last,zcount,'timeout']
  R.set(timeout=ms)
  R.push();R.add(z3.PbGe(P,q));v=R.check();zcount+=1
  if str(v)=='sat':
   M=R.model();F0=[M.eval(x,model_completion=True).as_long()for x in f]
   Y={x:0 for x in S}
   for x in Y:
    for i in inds(x):Y[x]^=F0[i]
   best={i:T[i][h]^Y[J[i]]for i in I}
   last=q
   R.pop()
   continue
  R.pop()
  if best:
   for i,y in best.items():T[i][h]=y
  return [last,zcount,str(v)]
 if best:
  for i,y in best.items():T[i][h]=y
 return [last,zcount,'sat-upper']

def main():
 A=load();R=[]
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3
  B={}
  for k,(_,F)in enumerate(A):
   for t in F:
    x,y=t[a],t[b];f,w=B.setdefault((x,y),(t.copy(),[0]*len(A)))
    w[k]^=t[h]
  T=[[t[j]if j!=h else w[0]for j in range(3)]for t,w in B.values()]
  V=[dyad(t[a],t[b])for t in T];L=nullspace(V);C=components(L,T)
  print('bank profile',h,len(T),len(T)-len(L),[(len(I),len(K),current_width(T,h,I))for I,K in C],flush=True)
  W=[]
  for I,K in C:
   z=current_width(T,h,I)
   f=block_opt(I,K,T,h,'exact',0)
   if f[0]is None:f=block_opt(I,K,T,h,'sat',25)
   r=current_width(T,h,I);W.append(dict(cols=len(I),nullity=len(K),before=z,after=r,out=f))
   print('block',h,W[-1],flush=True)
  F=[t for t in T if all(t)];r=len(F)
  assert tensor(F,6,6,6)=={(6*i+j,6*j+k):1<<(6*k+i)for i,j,k in product(range(6),repeat=3)}
  O=dict(axis=h,n=len(V),bankrank=len(V)-len(L),width=r,blocks=W);R.append(O)
  print(O,flush=True)
  if r<=153:
   p=Path(f'FMM-A2035-KW-mixed-bank-axis{h}-r{r}-verified-F2.txt')
   with p.open('x')as file:
    file.write(f'6 6 6 {r}\n')
    for t in F:file.write(' '.join(map(str,t))+'\n')
 with Path('FMM-A2035-KW-mixed-bank-152-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
