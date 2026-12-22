"""Exact lazy circuit clauses for mixed 6³ fixed-dyad support minimization."""
from pathlib import Path
from itertools import product,combinations
from random import Random
from collections import Counter,defaultdict
import argparse,json,time
import z3
from fmm_a2035_KW_mixed_bank_152 import load
from fmm_a2027_KW_nonuniform_sections import dyad,nullspace,components,tensor
from fmm_a1992_KW_rank153_F2_mod4_audit import inds

def seed(H,t):
 D=defaultdict(list)
 S=set()
 for j in range(3):
  for I in combinations(range(len(H)),j):
   x=y=0
   for i in I:x^=H[i][0];y^=H[i][1]
   m=sum(1<<i for i in I)
   for a,b in D[x]:
    if y!=b:S.add(a^m)
   D[x].append((m,y))
 if t>=5:
  for i,j,k in combinations(range(len(H)),3):
   a,x=H[i];b,y=H[j];c,z=H[k]
   l=(1<<i)^(1<<j)^(1<<k);w=x^y^z
   for m,v in D[a^b^c]:
    if w!=v:S.add(m^l)
 return S

def analyze(H,JJ):
 D={};bad=[]
 for i in JJ:
  x,y=H[i];z=1<<i
  while x:
   j=x.bit_length()-1
   if j not in D:D[j]=x,y,z;break
   a,b,c=D[j];x^=a;y^=b;z^=c
  else:
   if y:bad.append(z)
 return D,bad

def solve(H,weights,target,sec):
 rng=Random(2036); start=time.monotonic()
 b=[z3.Bool('s'+str(i))for i in range(len(H))]
 S=z3.SolverFor('QF_FD');S.add(z3.PbGe(list(zip(b,weights)),target))
 F=seed(H,5)
 # Keep only minimal clauses subsuming others from the tiny circuit census.
 D=set()
 for z in sorted(F,key=lambda m:(m.bit_count(),m)):
  h=list(inds(z));k=len(h)
  if any(sum(1<<i for i in I)in D for j in range(1,k)for I in combinations(h,j)):continue
  D.add(z)
 S.add(*[z3.Or(*[z3.Not(b[i])for i in inds(z)])for z in D])
 tried=0;n0=len(D)
 print('tiny circuit clauses',len(F),len(D),'target',target,flush=True)
 while True:
  msec=int(1000*(sec-(time.monotonic()-start)))
  if msec<=0:return None,dict(status='wall-time',models=tried,initial=n0,total=len(D))
  S.set(timeout=msec);p=S.check()
  if p!=z3.sat:return None,dict(status=str(p),models=tried,initial=n0,total=len(D))
  u=S.model();I=[i for i,x in enumerate(b)if z3.is_true(u.eval(x,model_completion=True))]
  assert sum(weights[i]for i in I)>=target
  R,C=analyze(H,I);tried+=1
  if not C:return R,dict(status='sat',models=tried,initial=n0,total=len(D),zeros=sum(weights[i]for i in I),support=I)
  for _ in range(8):
   rng.shuffle(I);_,C0=analyze(H,I);C.extend(C0)
  for z in set(C)-D:
   assert z
   a,c=0,0
   for i in inds(z):a^=H[i][0];c^=H[i][1]
   assert not a and c
   D.add(z);S.add(z3.Or(*[z3.Not(b[i])for i in inds(z)]))
  if tried%1000==0:print('models',tried,'clauses',len(D),flush=True)

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--axes',nargs='+',type=int,default=[0,1,2])
 P.add_argument('--seconds',type=int,default=60)
 P.add_argument('--output',default='FMM-A2036-KW-mixed-bank-lazy-circuits-result.json')
 Q=P.parse_args()
 A=load();J=[]
 for h in Q.axes:
  a,b=(h+1)%3,(h+2)%3;B={}
  for k,(_,F)in enumerate(A):
   for t in F:
    x,y=t[a],t[b];f,w=B.setdefault((x,y),(t.copy(),[0]*len(A)))
    w[k]^=t[h]
  T=[[t[j]if j!=h else w[0]for j in range(3)]for t,w in B.values()]
  V=[dyad(t[a],t[b])for t in T];L=nullspace(V);C=components(L,T)
  I,K=max(C,key=lambda p:len(p[1]))
  row={i:sum((k>>i&1)<<j for j,k in enumerate(K))for i in I}
  Hc=Counter((row[i],T[i][h])for i in I);H=list(Hc);weights=[Hc[k]for k in H]
  base=sum(not T[i][h]for i in I)
  print('axis',h,'component',len(I),len(K),'dedup',len(H),'current zero',base,flush=True)
  P,R=solve(H,weights,base+1,Q.seconds);J.append(dict(axis=h,r=len(I)-base,columns=len(I),nullity=len(K),certificate=R))
  print(J[-1],flush=True)
  if P is None:continue
  for i in I:
   x=row[i];y=T[i][h]
   for j in sorted(P,reverse=True):
    if x>>j&1:a0,b0,_=P[j];x^=a0;y^=b0
   T[i][h]=y
  F=[t for t in T if all(t)];r=len(F)
  assert tensor(F,6,6,6)=={(6*i+j,6*j+k):1<<(6*k+i)for i,j,k in product(range(6),repeat=3)}and r<=152
  with Path(f'FMM-A2036-KW-mixed-bank-axis{h}-r{r}-verified-F2.txt').open('x')as file:
   file.write(f'6 6 6 {r}\n')
   for t in F:file.write(' '.join(map(str,t))+'\n')
  print('VERIFIED',r,flush=True)
 with Path(Q.output).open('x')as file:json.dump(J,file,indent=2)
if __name__=='__main__':main()
