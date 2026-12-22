"""Exact shared-factor matrix kernel. Over F2 simultaneous rebases give
column dependence iff each relation block is idempotent. A maximal binary
shared-axis kernel of zero excludes all exact sign-lift same-axis rebases."""
from pathlib import Path
import collections as co,itertools as it,json,random
import z3
from fmm_a1992_KW_rank153_F2_mod4_audit import read,inds,rank
from fmm_a1987_KauersWood_667_F2_restriction import inv

def dyad(a,b):return sum(b<<(36*i)for i in inds(a))
def xors(xs):
 t=z3.BoolVal(False)
 for x in xs:t=z3.Xor(t,x)
 return t
def solve(O,ts,B):
 n=len(B);Y=[z3.Bool('w%d'%j)for j in range(n)]
 Z=[xors(Y[i]for i in range(n)if(B[i]>>k)&1)for k in range(ts)]
 s=z3.Solver();s.set(timeout=7000);s.add(z3.Or(Y));off=0
 for n0 in O:
  A=[Z[off+k*n0:off+(k+1)*n0]for k in range(n0)];off+=n0*n0
  for i,j in it.product(range(n0),repeat=2):
   s.add(xors(z3.And(A[i][l],A[l][j])for l in range(n0))==A[i][j])
 out=s.check();v=0
 if out==z3.sat:
  W=s.model()
  for i,w in enumerate(Y):
   if z3.is_true(W.eval(w,model_completion=True)):v^=B[i]
  assert v
 return str(out),v
def compact(F,h):
 a,b=(h+1)%3,(h+2)%3;E={};T=[]
 for f in F:
  d=dyad(f[a],f[b]);v=0
  while d:
   j=d.bit_length()-1
   if j not in E:E[j]=d,v^(1<<len(T));T.append(f.copy());break
   c,w=E[j];d^=c;v^=w
  else:
   for j in inds(v):T[j][h]^=f[h]
 return [t for t in T if all(t)]
def check(F):
 Z=[[0]*36 for _ in range(36)]
 for A,B,C in F:
  for i,j in it.product(inds(A),inds(B)):Z[i][j]^=C
 assert all(Z[a][b]==((1<<((b%6)*6+a//6))if a%6==b//6 else 0)for a in range(36)for b in range(36))
def apply(F,Groups,h,v):
 a,b=(h+1)%3,(h+2)%3;T=[];off=0
 def xor(L):
  z=0
  for x in L:z^=x
  return z
 for key,I in Groups:
  n=len(I);M=[(v>>(off+i*n))&((1<<n)-1)for i in range(n)];off+=n*n
  E=[]
  for r in(1,0):
   S=[sum(((((M[i]>>j)&1)^int(r==0 and i==j)))<<i for i in range(n))for j in range(n)]
   for w in S:
    if rank(E+[w])>len(E):E.append(w)
  assert len(E)==n
  E0=[sum(((q>>i)&1)<<j for j,q in enumerate(E))for i in range(n)]
  U=inv(E0,n)
  for l in range(n):
   z=[0,0,0];z[h]=key;z[a]=xor(F[I[j]][a]for j in inds(E[l]));z[b]=xor(F[I[j]][b]for j in inds(U[l]))
   assert all(z);T.append(z)
 return compact(T,h)
def main():
 P='FMM-A1989-KW-F2-improved-1.txt';F,d=read(P);R=[]
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3;G=co.defaultdict(list)
  for i,f in enumerate(F):G[f[h]].append(i)
  C=[];E={};K=[];t=0
  for I in G.values():
   for i,j in it.product(I,repeat=2):C.append(dyad(F[i][a],F[j][b]))
  for k,c0 in enumerate(C):
   y=1<<k;c=c0
   while c:
    j=c.bit_length()-1
    if j not in E:E[j]=(c,y);break
    z,w=E[j];c^=z;y^=w
   else:K.append(y)
  s,v=solve([len(I)for I in G.values()],len(C),K)if K else ('zero-kernel',0)
  W=dict(axis=h,group_sizes=co.Counter(map(len,G.values())),dyad_columns=len(C),kernel=len(K),solver=s)
  if v:
   T=apply(F,list(G.items()),h,v);assert len(T)<len(F);check(T)
   P0=f'FMM-A1998-KW-verified-F2-r{len(T)}-axis{h}.txt'
   with Path(P0).open('x')as file:
    file.write(f'6 6 6 {len(T)}\n')
    for f in T:file.write(' '.join(map(str,f))+'\n')
   W.update(reduced=len(T),seed=P0,proof=hex(v))
  print(W,flush=True);R.append(W)
 with open('FMM-A1998-KW-binary-idempotent-bank-reduction-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
