#!/usr/bin/env python3
"""Build/check the bounded-coefficient arbitrary-depth chart over Z."""
from collections import defaultdict
from pathlib import Path
import json
P=Path(__file__).parent
def add(H,K,s=1):
 t=defaultdict(int,H)
 for c,v in K.items():t[c]+=s*v
 return {c:v for c,v in t.items() if v}
def prod(A,B):
 c=defaultdict(int)
 for a,v in A.items():
  for b,w in B.items():c[tuple(sorted(a+b))]+=v*w
 return {a:v for a,v in c.items() if v}
def k(n):return {():n} if n else {}
def v(x,n=1):return {(x,):n}
def val(P,a):
 out=0
 for u,k in P.items():
  for j in u:k*=a[j]
  out+=k
 return out
class Matrix:
 def __init__(self,x,a):
  self.X={};self.Y={};self.Z={}
  self.R=self.rd=self.cd=0;self.master={};self.tests={}
  self.assign=dict(a);self.x=x
 def latent(self):self.R+=1;return self.R-1
 def row(self):self.rd+=1;return self.rd-1
 def col(self):self.cd+=1;return self.cd-1
 def put(self,D,i,j,P):
  assert (i,j) not in D
  if P:D[i,j]=P
 def xput(self,i,j,P):self.put(self.X,i,j,P)
 def yput(self,i,j,P):self.put(self.Y,i,j,P)
 def m(self,n):
  if n not in self.master:
   L,d=self.latent(),self.col()
   self.yput(L,d,v(n));self.master[n]=(L,d)
  return self.master[n]
 def occ(self,n,d,sign=1,reader=None):
  L0,k0=self.m(n)
  if k0==d and sign==1 and reader is None:return L0,n
  L=self.latent();t=f'occ_{L}';self.assign[t]=sign*self.assign[n]
  self.yput(L,d,v(t))
  if reader is not None:self.yput(L,reader,k(1))
  r=self.row()
  if d==k0:
   self.xput(r,L,k(1));self.xput(r,L0,k(-sign))
   self.tests[r,d]=add(v(t),v(n),-sign)
  else:
   Q=self.latent();w=f'bridge_{Q}';self.assign[w]=sign*self.assign[n]
   self.yput(Q,d,k(1));self.yput(Q,k0,k(1))
   self.xput(r,L,k(-1));self.xput(r,L0,k(-sign));self.xput(r,Q,v(w))
   self.tests[r,d]=add(v(w),v(t),-1)
   self.tests[r,k0]=add(v(w),v(n),-sign)
  return L,t
 def lin(self,y,L,t=0):
  _,d=self.m(y);r=self.row()
  E={}
  for n,s in L:
   a,occ=self.occ(n,d)
   self.xput(r,a,k(s));E=add(E,v(occ),s)
  self.tests[r,d]=E
  self.Z[r,d]=t
  return r,d
 def sq(self,src,dst):
  M,d=self.m(dst);rr=self.row();c=self.col()
  A,u=self.occ(src,d,1,reader=c);B,v0=self.occ(src,c,-1)
  t=f'product_{rr}';self.assign[t]=self.assign[src]
  self.xput(rr,A,v(t));self.xput(rr,B,k(1));self.xput(rr,M,k(-1))
  self.tests[rr,d]=add(prod(v(t),v(u)),v(dst),-1)
  self.tests[rr,c]=add(v(t),v(v0))
 def mul_gate(self,src1,src2,dst=None,expect=0):
  rr=self.row()
  if dst is None:
   M=None;d=self.col()
  else:M,d=self.m(dst)
  c=self.col()
  A,u=self.occ(src2,d,1,reader=c);B,v0=self.occ(src1,c,-1)
  t=f'product_{rr}';self.assign[t]=self.assign[src1]
  self.xput(rr,A,v(t));self.xput(rr,B,k(1))
  E=prod(v(t),v(u))
  if M is not None:self.xput(rr,M,k(-1));E=add(E,v(dst),-1)
  self.tests[rr,d]=E
  self.tests[rr,c]=add(v(t),v(v0))
  self.Z[rr,d]=expect
  return rr,d
 def exponential_depth(self):
  K=self.x
  self.lin('one',[('one',1)],1)
  self.lin('two',[('one',1),('one',1),('two',-1)])
  cur='two'
  for i,t in enumerate(bin(K)[3:]):
   nxt=f'acc_{i}_0';self.assign[nxt]=self.assign[cur]**2
   self.mul_gate(cur,cur,nxt);cur=nxt
   if t=='1':
    nxt=f'acc_{i}_1';self.assign[nxt]=2*self.assign[cur]
    self.mul_gate(cur,'two',nxt);cur=nxt
  assert self.assign[cur]==1<<K
  self.mul_gate('unit','unit',expect=1)
  return self.mul_gate(cur,'unit',expect=0)
 def chain(self):
  r=self.x
  for i in range(r):self.sq(f'x{i}',f'x{i+1}')
  self.lin('d0',[('d0',1)],1)
  for i in range(r+1):self.lin(f'd{i+1}',[(f'd{i}',1),(f'd{i}',1),(f'd{i+1}',-1)])
  return self.lin(f'd{r+1}',[(f'x{r}',1),(f'd{r+1}',-1)],1)
 def finish(self,failed,mod,sign=-1):
  # All unspecified tails are fixed constants, with no concealed variable equations.
  W=defaultdict(dict)
  for (i,k),x in self.X.items():
   for (k0,j),y in self.Y.items():
    if k0==k:W[i,j]=add(W[i,j],prod(x,y))
  for (i,j) in ((i,j) for i in range(self.rd) for j in range(self.cd)):
   if (i,j) in self.tests:
    assert W[i,j]==self.tests[i,j],((i,j),W[i,j],self.tests[i,j])
   else:
    assert set(W[i,j])<={()},((i,j),W[i,j])
    if W[i,j]:self.Z[i,j]=W[i,j][()]
  assert all(abs(n)<=1 for n in self.Z.values())
  dims=[self.R+self.rd,self.R+self.cd,1]
  U={(i,i,0):1 for i in range(self.R)}
  terms=[]
  X=[{i:1} for i in range(self.R)];Y=[{i:1} for i in range(self.R)]
  for o,D in enumerate((self.X,self.Y)):
   for (i,j),T in D.items():
    row,col=(i+self.R,j) if o==0 else (i,j+self.R)
    z=val(T,self.assign)
    (X[col] if o==0 else Y[row])[row if o==0 else col]=z
    if set(T)<={()}:U[row,col,0]=z
    else:
     num=dims[2];dims[2]+=1;U[row,col,num]=1
     terms.append(({row:1},{col:1},{num:1,0:-z}))
  for (i,j),z in self.Z.items():U[i+self.R,j+self.R,0]=z
  terms+=[(x,y,{0:1}) for x,y in zip(X,Y)]
  ts=defaultdict(int)
  for x,y,z in terms:
   for i,a in x.items():
    for j,b in y.items():
     for k,c in z.items():ts[i,j,k]+=a*b*c
  def diff(T):return {k:T.get(k,0)-U.get(k,0) for k in set(T)|set(U) if T.get(k,0)!=U.get(k,0)}
  d=diff(ts);pos=(failed[0]+self.R,failed[1]+self.R,0)
  assert d=={pos:sign*mod}
  ts[pos]-=sign*mod
  assert diff(ts)=={}
  U={k:n for k,n in U.items() if n};assert all(abs(z)==1 for z in U.values())
  assert len(terms)==self.R+dims[2]-1
  return dict(shape=dims,anchor=self.R,stars=dims[2]-1,length=len(terms),success_mod=mod,fail_mod=2*mod,
              target_nonzero_entries=len(U),coefficients=[list(t)+[z] for t,z in sorted(U.items())],
              modular_tape=terms,integer_correction=[list(pos),-sign*mod])
R={}
for K in (4,13,64,1024):
 A=dict(one=1,two=2,unit=1)
 M=Matrix(K,A);f=M.exponential_depth()
 D=M.finish(f,1<<K,sign=1);R[K]=D
 print(K,json.dumps({k:v for k,v in D.items() if k not in ('coefficients','modular_tape','success_mod','fail_mod','integer_correction')},sort_keys=True),flush=True)
(P/'compile_ternary_exponential_depth_result.json').write_text(json.dumps(R,indent=2)+'\n')
