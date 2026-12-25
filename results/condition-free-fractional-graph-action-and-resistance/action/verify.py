#!/usr/bin/env python3
from fractions import Fraction as F
from random import Random
import json, math

def mat(n,m,f=lambda i,j:0):return [[F(f(i,j)) for j in range(m)] for i in range(n)]
def eye(n):return mat(n,n,lambda i,j:i==j)
def diag(v):return mat(len(v),len(v),lambda i,j:v[i] if i==j else 0)
def tr(a):return list(map(list,zip(*a)))
def mm(a,b):
 return mat(len(a),len(b[0]),lambda i,j:sum(x*y for x,y in zip(a[i],(r[j] for r in b))))
def add(a,b):return mat(len(a),len(a[0]),lambda i,j:a[i][j]+b[i][j])
def sc(a,s):return mat(len(a),len(a[0]),lambda i,j:a[i][j]*s)
def sub(a,b):return add(a,sc(b,-1))
def block(a,i,j):return [[a[u][v] for v in j] for u in i]
def inv(a):
 n=len(a); b=[row[:]+e for row,e in zip(a,eye(n))]
 for k in range(n):
  p=next(i for i in range(k,n) if b[i][k]);b[k],b[p]=b[p],b[k];d=b[k][k];b[k]=[x/d for x in b[k]]
  for i in range(n):
   if i!=k and b[i][k]:
    z=b[i][k];b[i]=[x-z*y for x,y in zip(b[i],b[k])]
 return [r[n:] for r in b]
def schur(a,w,h):
 if not h:return block(a,w,w)
 return sub(block(a,w,w),mm(mm(block(a,w,h),inv(block(a,h,h))),block(a,h,w)))
def psd(a):
 b=[r[:] for r in a];n=len(b)
 for i in range(n):
  d=b[i][i]
  if d<0:return False
  if d==0:
   if any(b[i][j] for j in range(i+1,n)):return False
   continue
  for j in range(i+1,n):
   for k in range(i+1,n):b[j][k]-=b[j][i]*b[i][k]/d
 return True
def lap(n,edges):
 a=mat(n,n)
 for u,v,w in edges:
  a[u][u]+=w
  if v>=0:a[v][v]+=w;a[u][v]-=w;a[v][u]-=w
 return a
def power2(k):return F(2)**k

def main():
 rng=Random(6251633); counts={k:0 for k in ['dual_congruence','relative_dual_limit','inverse_schur','positive_schur','physical_energy','mass_metric','attachment_inverse','envelope_gradient','covariance_factor','prefix_transpose','radix_suffix','radix_search','huge_exponent_sign']}
 for fixture in range(120):
  # two W branches whose low roots have distinct free offsets, common physical root.
  # s high/W/low positive, root s=0; all masses and positive s squares.
  # high -> W -> low -> root; extra energy cross edge between active W vertices.
  grounded=fixture%2==0
  n=6 if grounded else 7
  parents=[2,3,4,5,6 if not grounded else -1,6 if not grounded else -1]+([] if grounded else [-1])
  roots=[] if grounded else [6]; high=[0,1];w=[2,3];low=[4,5]+roots; allidx=list(range(n))
  ms=[1,2,4,8,16,32]+([] if grounded else [64]); masses=[F(x*x) for x in ms]
  k=12+fixture%5; ss=[power2(2*k),power2(2*k+4),F(4),F(1),power2(-2*k),power2(-2*k-2)]+([] if grounded else [F(0)])
  sqrt_s=[power2(k),power2(k+2),F(2),F(1),power2(-k),power2(-k-1)]+([] if grounded else [F(0)])
  edges=[(u,parents[u],ss[u]*masses[u]) for u in range(6)]
  edges.extend([(2,3,F(rng.randrange(1,8))*min(edges[4][2],edges[5][2])/8),(0,2,F(rng.randrange(1,8))*edges[0][2]/16),(1,3,F(rng.randrange(1,8))*edges[1][2]/16)])
  L=lap(n,edges);Mhalf=diag(ms);Mh_inv=diag([1/F(x) for x in ms]);H=mm(mm(Mh_inv,L),Mh_inv)
  def descendant(i,u):
   while i>=0:
    if i==u:return True
    i=parents[i]
   return False
  Ft=mat(n,n,lambda i,j:F(ms[i],ms[j]) if descendant(i,j) else 0);Finv=inv(Ft);J=mm(tr(Ft),Ft);U=mm(mm(tr(Ft),H),Ft)
  C=mat(n,n,lambda i,j:U[i][j]/(sqrt_s[i]*sqrt_s[j]) if sqrt_s[i] and sqrt_s[j] else i==j)
  t=F(rng.randrange(4,9),4);Q=add(J,sc(U,1/t))
  assert mm(mm(Finv,inv(add(H,sc(eye(n),t)))),tr(Finv))==sc(inv(Q),1/t)
  counts['dual_congruence']+=1
  G=sub(J,mm(mm(J,inv(Q)),J));G2=mm(mm(tr(Ft),sub(eye(n),sc(inv(add(H,sc(eye(n),t))),t))),Ft);assert G==G2
  counts['positive_schur']+=1
  Qp=mat(n,n,lambda i,j:(J[i][j] if i not in high and j not in high else 0)+(U[i][j]/t if i not in low and j not in low else 0))
  # literal relatively accurate separated-scale full Q' even including zero root.
  assert psd(sub(Qp,sc(Q,F(15,16)))) and psd(sub(sc(Q,F(17,16)),Qp));counts['relative_dual_limit']+=1
  J0=schur(J,w,low);C0=schur(C,w,high);SW=diag([sqrt_s[i] for i in w]);U0=mm(mm(SW,C0),SW);Q0=add(J0,sc(U0,1/t));R0=inv(Q0);assert block(inv(Qp),w,w)==R0;counts['inverse_schur']+=1
  # Eliminate high physical vertices, identify low to energy root (zero). W singleton active in each cluster.
  Lloc=schur(L,w,high);msW=diag([ms[i] for i in w]);msW_inv=diag([1/F(ms[i]) for i in w]);assert mm(mm(msW_inv,Lloc),msW_inv)==U0;counts['physical_energy']+=1
  agg=[masses[0]+masses[2],masses[1]+masses[3]];rt=[masses[4],masses[5]]
  # Physical unknowns (Y_2,Y_3,p_4,p_5), p offsets separate even in grounded component.
  Ephys=mat(4,4,lambda i,j:Lloc[i][j]/t if i<2 and j<2 else 0)
  Gphys=add(Ephys,lap(4,[(0,2,agg[0]),(1,3,agg[1]),(2,-1,rt[0]),(3,-1,rt[1])]))
  Jgraph=lap(4,[(0,2,agg[0]),(1,3,agg[1]),(2,-1,rt[0]),(3,-1,rt[1])]);Jp=mm(mm(msW_inv,schur(Jgraph,[0,1],[2,3])),msW_inv);assert Jp==J0;counts['mass_metric']+=1
  P=mat(2,4,lambda i,j:msW[i][i] if i==j else 0);Gi=inv(Gphys);assert mm(mm(P,Gi),tr(P))==R0;counts['attachment_inverse']+=1
  X=mat(2,1,lambda i,j:rng.randrange(-7,8));Xphys=mm(msW_inv,X);rhs=mat(4,1,lambda i,j:agg[i]*Xphys[i][0] if i<2 else -agg[i-2]*Xphys[i-2][0]);V=mm(Gi,rhs)
  grad=mat(2,1,lambda i,j:agg[i]*(Xphys[i][0]-V[i][0]+V[i+2][0])/ms[w[i]])
  assert grad==mm(sub(J0,mm(mm(J0,R0),J0)),X);counts['envelope_gradient']+=1
  # covariance of one independent sign per physical incidence edge, using their exact weighted outer products.
  # no sqrt of a generic weight required for the exact covariance identity.
  assert mm(mm(mm(mm(P,Gi),Gphys),Gi),tr(P))==R0;counts['covariance_factor']+=1
  # General bounded parent prefix + adjoint (one branch containing three active vertices).
  mmass=[1,2,4,8]; par=[1,2,3,-1];Uf=mat(3,3,lambda i,j:F(mmass[i],mmass[j]) if j>=i else 0)
  xi=mat(3,1,lambda i,j:rng.randrange(-4,5)); yf=mat(3,1);z=mat(3,1,lambda i,j:rng.randrange(-4,5));zf=mat(3,1,lambda i,j:z[i][j]);
  for i in reversed(range(3)):yf[i][0]=xi[i][0]+(F(mmass[i],mmass[i+1])*yf[i+1][0] if i<2 else 0)
  for i in range(2):zf[i+1][0]+=F(mmass[i],mmass[i+1])*zf[i][0]
  assert yf==mm(Uf,xi) and zf==mm(tr(Uf),z);counts['prefix_transpose']+=1
 # Huge radix indices; literal four-root combination. Compare modular suffix telescope on every distinct suffix position; leading search against exact sparse balanced dict.
 prime=2305843009213693951;R=2**24
 def nearest(a):return (a+R//2)//R
 def merge(maps,signs):
  d={}
  for a,s in zip(maps,signs):
   for j,v in a.items():d[j]=d.get(j,0)+s*v
  return {j:v for j,v in d.items() if v}
 def modpow(j):return pow(R,j,prime)
 for _ in range(400):
  rawmaps=[]
  for j in range(4):
   a={}
   for i in range(15):
    k=rng.choice([rng.randrange(-5,6),10**15+rng.randrange(-5,6),-10**15+rng.randrange(-5,6)]);a[k]=a.get(k,0)+rng.randrange(-1000,1001)*R+rng.randrange(-100,101)
   rawmaps.append(a)
  # deliberately identical path cancellation plus a carried tiny residual in one case.
  if _%3==0:rawmaps[1]=rawmaps[0].copy()
  if _%5==0:rawmaps[3]=rawmaps[2].copy()
  signs=[1,-1,1,-1];d=merge(rawmaps,signs);ks=set(d)|{j+1 for j in d};bal={j:d.get(j,0)-R*nearest(d.get(j,0))+nearest(d.get(j-1,0)) for j in ks};bal={j:v for j,v in bal.items() if v};assert all(abs(v)<3*R//4 for v in bal.values())
  lo=min(ks,default=-1)-1;hi=max(ks,default=1)+1
  def residue(h):return (sum(v*modpow(j) for a,s in zip(rawmaps,signs) for j,v0 in a.items() if j>=h for v in [s*v0])+nearest(d.get(h-1,0))*modpow(h))%prime
  for h in ks|{lo,hi}:
   assert residue(h)==sum(v*modpow(j) for j,v in bal.items() if j>=h)%prime
   assert bool(residue(h))==any(j>=h for j in bal);counts['radix_suffix']+=1
  if residue(lo):
   l,r=lo,hi
   while l+1<r:
    h=(l+r)//2
    if residue(h):l=h
    else:r=h
   assert l==max(bal);counts['radix_search']+=1
   # leading dominance against literal short integer after retaining nearby nonzero bins
   near={j:v for j,v in bal.items() if j>=l-5};num=sum(v*R**(j-(l-5)) for j,v in near.items());assert (num>0)==(bal[l]>0);counts['huge_exponent_sign']+=1
  else:assert not bal
 print(json.dumps(counts,sort_keys=True,indent=2))
if __name__=='__main__':main()
