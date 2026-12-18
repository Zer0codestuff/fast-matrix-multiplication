"""GL_t(Z) lift of a prescribed primitive direction in an optimal 3-adic Smith column."""
from fmm_a32_force_rank2_contact import *
from random import Random
from fmm_a15_weighted_crop import matinv

def mm(A,B):
   return [[ip(x,y) for y in zip(*B)] for x in A]
def invint(A):
   N=matinv([list(map(F,row)) for row in A]);assert all(w.denominator==1 for v in N for w in v)
   return [list(map(int,r)) for r in N]
def det(A):
   B=[list(map(F,r)) for r in A];d=F(1)
   for j in range(len(B)):
      p=next((k for k in range(j,len(B)) if B[k][j]),None)
      if p is None:return 0
      if p!=j:B[p],B[j]=B[j],B[p];d=-d
      t=B[j][j];d*=t
      for k in range(j+1,len(B)):
         if B[k][j]:B[k]=list(add(B[k],B[j],b=-B[k][j]/t))
   assert d.denominator==1
   return int(d)
def complete_unit(v,j):
   n=len(v);E=eye(n);x=list(v)
   for r in range(1,n):
      u,t=x[0],x[r]
      if not t:continue
      g,a,b=egcd(u,t)
      E[0],E[r]=list(add(E[0],E[r],a,b)),list(add(E[0],E[r],-t//g,u//g))
      x[0],x[r]=g,0
   if x[0]<0:x[0]=-x[0];E[0]=[-x for x in E[0]]
   assert x[0]==1
   E[0],E[j]=E[j],E[0]
   if det(E)==-1:
     i=(j+1)%n;E[i]=[-x for x in E[i]]
   H=invint(E);assert det(H)==1 and [r[j] for r in H]==list(v)
   return H

def lift_sl(A,q):
   n=len(A)
   if n==1:assert A[0][0]%q==1;return [[1]]
   W=[[u%q for u in row] for row in A];ops=[]
   def go(i,j,x):
      x=x%q
      if x>q//2:x-=q
      if not x:return
      W[i]=[(a+x*b)%q for a,b in zip(W[i],W[j])];ops.append((i,j,x))
   def rot(i,j,x):
      go(i,j,x);go(j,i,-pow(x,-1,q));go(i,j,x)
   for i in range(n):
      r=next(j for j in range(i,n) if W[j][i]%3)
      if r!=i:rot(i,r,1)
      u=pow(W[i][i],-1,q)
      if u!=1:
        assert i+1<n
        rot(i,i+1,-1);rot(i,i+1,u)
      assert W[i][i]==1
      for r in range(n):
        if r!=i:go(r,i,-W[r][i])
   assert W==eye(n)
   V=eye(n)
   for i,j,x in reversed(ops):V[i]=list(add(V[i],V[j],b=-x))
   assert det(V)==1 and all((x-y)%q==0 for u,v in zip(V,A) for x,y in zip(u,v))
   return V

def smith_stabilizer(x,e,j):
   n=len(x);assert len(e)==n and n>=2 and gcd(*x)==1
   p0=max(a-v3(t) for a,t in zip(e,x));assert p0==e[j]
   h=next(i for i,u in enumerate(e) if u==e[j] and v3(x[i])==0)
   V0=complete_unit(x,j);q=3**(max(e)-min(e))
   if q==1:return V0
   V=eye(n)
   for i in range(n):V[i][j],V[i][h]=V[i][h],V[i][j]
   for i in range(n):V[i][j]=x[i]%q
   d=det(V);z=pow(d,-1,q)
   j1=(j+1)%n
   for i in range(n):V[i][j1]=V[i][j1]*z%q
   H=[[t%q for t in r] for r in mm(invint(V0),V)]
   assert all(H[i][j]==(i==j) for i in range(n))
   I=[i for i in range(n) if i!=j]
   L=lift_sl([[H[r][s] for s in I] for r in I],q)
   A=eye(n)
   for s in I:
      y=H[j][s];A[j][s]=y-q if y>q//2 else y
   for ir,r in enumerate(I):
      for js,s in enumerate(I):A[r][s]=L[ir][js]
   V1=mm(V0,A)
   assert [r[j] for r in V1]==list(x) and det(V1)==1
   assert all(v3(w)>=max(0,e[r]-e[s]) for r,row in enumerate(V1) for s,w in enumerate(row))
   return V1

def apply_basis(T,k,ids,side,V,B,C,d,g):
    U=invint(V)
    X=[mix([tuple(map(F,b)) for b in B],[V[u][j] for u in range(len(ids))]) for j in range(len(ids))]
    Y=[mix([sc(tuple(map(F,w)),F(g[n],d)) for n,w in enumerate(C)],u) for u in U]
    w=primitive(T[ids[0]][k])[0]
    other=({0,1,2}-{k,side}).pop()
    T0=list(T)
    for r,x,y in zip(ids,X,Y):
       t=[None]*3;t[k]=tuple(map(F,w));t[side]=x;t[other]=y;T0[r]=tuple(t)
    return T0,V

def force_general(T,k,ids,side,direction,j,optimal=True):
    e,B,C,d,g=block(T,k,ids,side)
    x=coord(B,direction)
    assert x is not None
    V=smith_stabilizer(x,e,j) if optimal else complete_unit(x,j)
    return apply_basis(T,k,ids,side,V,B,C,d,g)

def selftest():
    R=Random(21043906);c=0
    for _ in range(2200):
       t=R.randrange(2,7);e=sorted(R.randrange(-3,4) for _ in range(t))
       j=R.randrange(t)
       h=R.choice([i for i,a in enumerate(e) if a==e[j]])
       x=[R.randrange(-17,18)*3**max(0,a-e[j]) for a in e]
       x[h]=R.choice((-1,1,2,-2,5,-5))
       if gcd(*x)!=1:continue
       V=smith_stabilizer(x,e,j);assert all(V[i][j]==x[i] for i in range(t));c+=1
    assert c>1800;return c
if __name__=='__main__':print('exact integral lift checks',selftest())
