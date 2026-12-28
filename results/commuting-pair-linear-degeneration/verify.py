#!/usr/bin/env python3
import itertools,json
import core as c
from core import Field,poly,add,sub,neg,mul,prod,summ,val,shift,divexact,lab,weight

def eye(n):return [[(1,) if i==j else () for j in range(n)] for i in range(n)]
def zmat(n):return [[() for j in range(n)] for i in range(n)]
def madd(A,B):return [[add(x,y) for x,y in zip(a,b)]for a,b in zip(A,B)]
def msub(A,B):return [[sub(x,y) for x,y in zip(a,b)]for a,b in zip(A,B)]
def smul(s,A):return [[mul(s,x) for x in a]for a in A]
def mm(A,B):return [[summ(mul(A[i][k],B[k][j]) for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def mv(A,u):return [summ(mul(a,b) for a,b in zip(row,u)) for row in A]
def diag(a):return [[a[i] if i==j else () for j in range(len(a))]for i in range(len(a))]
def det(A):
 n=len(A)
 if n==0:return (1,)
 if n==1:return A[0][0]
 return summ(neg(prod(A[i][p[i]]for i in range(n))) if sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))%2 else prod(A[i][p[i]]for i in range(n)) for p in itertools.permutations(range(n)))
def krylov(A,u):
 cols=[u]
 for _ in range(1,len(A)):cols.append(mv(A,cols[-1]))
 return [list(row)for row in zip(*cols)]
def deg(A):return max((len(x)-1 for row in A for x in row),default=-1)
def degp(a):return len(a)-1
def mdiv(A,d):return [[divexact(x,d)for x in row]for row in A]
def mod0(A):return [[x[0] if x else 0 for x in row]for row in A]
def mpows(A,n):
 out=[eye(len(A))]
 for _ in range(1,n):out.append(mm(out[-1],A))
 return out

import random
C={'cases':0,'physical_commuting_cells':0,'physical_evaluation_cells':0,'actual_depth_blocks':0,'weighted_entry_guards':0,'inverse_pole_guards':0,'Hensel_contraction_steps':0,'actual_formal_eigen_cells':0,'actual_inverse_cells':0,'actual_rank_one_factor_cells':0,'literal_physical_leading_cells':0}
profiles=[]
def zp(m,n):return [[()for _ in range(n)]for _ in range(m)]
def outer(a,b):return [[mul(x,y)for y in b]for x in a]
def tr(A):return [list(r)for r in zip(*A)]
def pw(x,j):return prod([x]*j)
def trim(a,P):return poly(a[:P])
def trimM(A,P):return [[trim(x,P)for x in row]for row in A]
def xrem(a,p):
 a=list(a)
 while len(a)>=len(p):
  z=a[-1];d=len(a)-len(p)
  for j,x in enumerate(p):a[d+j]=sub(a[d+j],mul(x,z))
  while a and not a[-1]:a.pop()
 return a
def xeval(p,z):return summ(mul(x,pw(z,j))for j,x in enumerate(p))
def lagnum(labels,j):
 p=[(1,)]
 for i,x in enumerate(labels):
  if i!=j:p=c.xmul(p,[neg(x),(1,)])
 return p,prod(sub(labels[j],x)for i,x in enumerate(labels)if i!=j)
def seriesdiv(N,D,P):
 g=val(D);assert D and val(N)>=g
 N=N[g:];D=D[g:];iv=c.F.inv(D[0]);ans=[]
 for i in range(P):
  v=N[i]if i<len(N)else 0
  for j in range(1,min(i+1,len(D))):
   if D[j] and ans[i-j]:v=c.F.add(v,c.F.neg(c.F.mul(D[j],ans[i-j])))
  ans.append(c.F.mul(v,iv))
 return poly(ans)
def solveH(M,h,P):
 m=len(M);bet=[M[i][i]for i in range(m)];diagM=diag(bet);E=msub(M,diagM)
 assert all(val(E[i][j])>=h for i in range(m)for j in range(m))
 cols=[];eigs=[]
 for i in range(m):
  w=[()]*m
  for step in range(P+3):
   v=w[:];v[i]=(1,)
   Ev=mv(E,v);delta=Ev[i]
   nv=[()if k==i else seriesdiv(sub(mul(delta,w[k]),Ev[k]),sub(bet[k],bet[i]),P)for k in range(m)]
   C['Hensel_contraction_steps']+=1
   if nv==w:break
   w=nv
  else:raise AssertionError('no convergence')
  v=w[:];v[i]=(1,);mu=trim(add(bet[i],mv(E,v)[i]),P)
  assert all(not trim(sub(x,mul(mu,y)),P)for x,y in zip(mv(M,v),v));C['actual_formal_eigen_cells']+=m
  cols.append(v);eigs.append(mu)
 S=tr(cols);Z=msub(eye(m),S);inv=eye(m);term=eye(m)
 for _ in range(P+2):
  term=trimM(mm(term,Z),P)
  if not any(x for row in term for x in row):break
  inv=madd(inv,term)
 else:raise AssertionError('no Neumann termination')
 assert trimM(mm(S,inv),P)==eye(m);C['actual_inverse_cells']+=m*m
 return S,inv,eigs

for F in (Field(2),Field(3),Field(4,0b111),Field(5),Field(8,0b1011),Field(101)):
 c.F=F;rng=random.Random(9384+F.q)
 for lengths in ([1,2],[1,1,2],[1,2,3],[2,2,3]):
  b=len(lengths);n=sum(lengths);Smax=max(lengths);off=[sum(lengths[:i])for i in range(b)]
  h=3
  p=1
  while p<n:p*=F.q;h+=1
  counts=[b]+[sum(l>=j for l in lengths)for j in range(1,Smax+1)]
  Ls=[3*h*counts[j-1]for j in range(1,Smax+1)]
  xi=[shift(add((0,1),shift(lab(j),1)),Ls[j])for j in range(Smax)]
  assert len(set(xi))==Smax
  pbank=[[(1,)]]
  for x in xi:pbank.append(c.xmul(pbank[-1],[neg(x),(1,)]))
  A=zp(n,n);B=zp(n,n);Eeval=zp(n,n)
  def place(M,block,i,j):
   for r,row in enumerate(block):
    for k,v in enumerate(row):M[off[i]+r][off[j]+k]=v
  for i,l in enumerate(lengths):
   cols=[]
   for j in range(l):
    f=xrem([() for _ in range(j+1)]+[(1,)],pbank[l]);cols.append(f+[()]*(l-len(f)))
   place(A,tr(cols),i,i);place(Eeval,[[pw(xi[j],k)for k in range(l)]for j in range(l)],i,i)
  lifts={}
  for i,L in enumerate(lengths):
   for j,l in enumerate(lengths):
    g=[poly([rng.randrange(F.q)])for _ in range(min(l,L))]
    if L==l and i>j:g[0]=()
    g=xrem(g,pbank[min(l,L)])
    if not g:g=[()]
    f=g
    if L>l:
     for node in xi[l:L]:f=c.xmul(f,[neg(node),(1,)])
    if i==j:
     f=f[:];f[0]=add(f[0],lab(i))
    lifts[i,j]=f
    cols=[]
    for k in range(l):
     ff=xrem([()]*k+f,pbank[L]);cols.append(ff+[()]*(L-len(ff)))
    place(B,tr(cols),i,j)
  assert mm(A,B)==mm(B,A);C['physical_commuting_cells']+=n*n
  B_ev=zp(n,n);A_ev=zp(n,n);qA=0
  for i,l in enumerate(lengths):
   for j in range(l):
    A_ev[off[i]+j][off[i]+j]=xi[j]
    lnum,lden=lagnum(xi[:l],j);qA=max(qA,val(lden));assert val(lden)<=sum(Ls)+3*Smax;C['inverse_pole_guards']+=1
  for i,L in enumerate(lengths):
   for k,l in enumerate(lengths):
    for j in range(L):
     v=xeval(lifts[i,k],xi[j])
     if j<l:B_ev[off[i]+j][off[k]+j]=v
     else:assert not v
  assert mm(Eeval,A)==mm(A_ev,Eeval)and mm(Eeval,B)==mm(B_ev,Eeval);C['physical_evaluation_cells']+=2*n*n
  qD=h*(b-1);q=qA+qD;P=q+5
  rec=[zp(n,n),zp(n,n),zp(n,n)]
  for j in range(Smax):
   ids=[i for i,l in enumerate(lengths)if l>j];m=len(ids)
   dblock=[[B_ev[off[i]+j][off[k]+j]for k in ids]for i in ids]
   Md=zp(m,m)
   for a in range(m):
    for k in range(m):
     x=dblock[a][k];sh=h*(k-a)
     Md[a][k]=shift(x,sh)if sh>=0 else c.de_shift(x,-sh)
     if a!=k:assert val(Md[a][k])>=h;C['weighted_entry_guards']+=1
   for a in range(m):
    for k in range(a+1,m):
     assert sub(Md[a][a],Md[k][k]) and val(sub(Md[a][a],Md[k][k]))<=h-2;C['weighted_entry_guards']+=1
   S,inv,eigs=solveH(Md,h,P);C['actual_depth_blocks']+=1
   for ii in range(m):
    cv=[()]*n;rv=[()]*n
    for a,i in enumerate(ids):
     l=lengths[i];num,den=lagnum(xi[:l],j)
     for k in range(l):
      cv[off[i]+k]=seriesdiv(shift(mul(num[k],S[a][ii]),qA+h*a),den,q+1)
      rv[off[i]+k]=trim(shift(mul(inv[ii][a],pw(xi[j],k)),qD-h*a),q+1)
    Z=trimM(outer(cv,rv),q+1)
    for k,z in enumerate(((1,),xi[j],eigs[ii])):rec[k]=trimM(madd(rec[k],smul(trim(z,q+1),Z)),q+1)
    C['actual_rank_one_factor_cells']+=2*n
  assert rec==[smul(shift((1,),q),eye(n)),smul(shift((1,),q),[[trim(x,1)for x in row]for row in A]),smul(shift((1,),q),[[trim(x,1)for x in row]for row in B])]
  C['literal_physical_leading_cells']+=3*n*n;C['cases']+=1
  profiles.append([F.q,lengths,qA,qD,q,h])
print(json.dumps({'counts':C,'profiles':profiles,'total_checks':sum(C.values()),'fixture':'actual nested module homomorphisms, weighted shared-depth blocks, Hensel eigenvectors and literal physical polynomial tensor leading coefficients'},sort_keys=True,separators=(',',':')))
