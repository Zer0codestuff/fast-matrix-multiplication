"""Standalone exact integer and finite-field verifications for the two-row outer jet."""
from itertools import product
from collections import defaultdict
from random import Random
import json
STR=[({0:1,3:1},{0:1,3:1},{0:1,3:1}),
   ({2:1,3:1},{0:1},{1:1,3:-1}),
   ({0:1},{1:1,3:-1},{2:1,3:1}),
   ({3:1},{2:1,0:-1},{0:1,1:1}),
   ({0:1,1:1},{3:1},{0:-1,2:1}),
   ({2:1,0:-1},{0:1,1:1},{3:1}),
   ({1:1,3:-1},{2:1,3:1},{0:1})]

def rank(A,p):
 n=0;A=[list(v)for v in A]
 if not A:return 0
 for c in range(len(A[0])):
  o=next((i for i in range(n,len(A))if A[i][c]%p),None)
  if o is None:continue
  A[n],A[o]=A[o],A[n];s=pow(A[n][c]%p,-1,p)
  for i in range(n+1,len(A)):
   k=A[i][c]*s%p
   if k:A[i]=[(x-k*y)%p for x,y in zip(A[i],A[n])]
  n+=1
 return n

def emit(**kw):print(json.dumps(kw,sort_keys=True))
def cole(A,f):return tuple((f(j),v)for j,v in A.items())
def width(b):
 T=[(1,(((2*i,1),),((2*j,1),),((2*(2*j+i),1),)))for i,j in product(range(2),range(b))]
 for u in range(0,b-1,2):
  for A,B,C in STR:
   T.append((1,(tuple(A.items()),cole(B,lambda j:2*(u+j%2)+1-j//2),
             cole(C,lambda j:2*(2*u+j)+1))))
 if b%2:
  j=b-1
  for i,d in product(range(2),repeat=2):
   T.append((1,(((2*i+d,1),),((2*j+1-d,1),),((2*(2*j+i)+1,1),))))
 M=defaultdict(int)
 for w,(A,B,C) in T:
  for ((a,x),(d,y),(c,z))in product(A,B,C):M[a,d,c]+=w*x*y*z
 E={(2*i+p,2*j+q,2*(2*j+i)+p+q):1
    for i,j,p,q in product(range(2),range(b),range(2),range(2))if p+q<2}
 assert {key:v for key,v in M.items()if v}==E
 assert len(T)==(11*b+1)//2
 return len(T),32*b*b
def kernel(A,n,p):
 A=[list(x)for x in A];P=[];r=0
 for j in range(n):
  v=next((i for i in range(r,len(A))if A[i][j]%p),None)
  if v is None:continue
  A[r],A[v]=A[v],A[r];u=pow(A[r][j]%p,-1,p)
  A[r]=[(t*u)%p for t in A[r]]
  for i in range(len(A)):
   if i!=r and A[i][j]%p:A[i]=[(x-A[i][j]*y)%p for x,y in zip(A[i],A[r])]
  P.append(j);r+=1
 V=[]
 for i in range(n):
  if i in P:continue
  x=[0]*n;x[i]=1
  for j,a in enumerate(P):x[a]=-A[j][i]%p
  V.append(x)
 return V
def basis(n,i):return [int(i==j)for j in range(n)]
def comb(table,c,k,p):
 return [sum(a*b for a,b in zip(c,row))%p for row in zip(*table)] if table else [0]*k
def mat(a,b,p):return [x*y%p for x in a for y in b]
def add(*vectors,p):return [sum(c)%p for c in zip(*vectors)]
def run_canonical(p,seed):
 G=Random(seed)
 # Two right blocks, two one-dimensional regular blocks.
 ell=[1,max(1,min(3,p-1))]
 eval_reg=[0,p-1]
 blocks=[];X=[];r=0;v=sum(ell)+len(eval_reg)
 for h in ell:
  d0=len(X)
  for j in range(h+1):
   X.append(basis(v,r+j)if j<h else [0]*v)
   X[-1]+=basis(v,r+j-1)if j>0 else [0]*v
  blocks.append((h,d0));r+=h
 for lam in eval_reg:
  b=basis(v,r);X.append(b+mat([lam],b,p));r+=1
 d=len(X);assert rank(X,p)==d
 # Random linear section and intrinsic error; D first row suffices.
 k=G.randrange(1,4);e0=G.randrange(4)
 def rnd(n):return [G.randrange(p)for _ in range(n)]
 D=[rnd(v)for _ in range(d)]
 J=[rnd(v)for _ in range(e0)]
 f=[rnd(v)for _ in range(k)]
 g=[rnd(v)for _ in range(k)]
 R=[];P=[];O=[]
 for i in range(d+2*k+20):
  t=G.randrange(p);w=rnd(k)
  z=[]
  for h,off in blocks:
   c=G.randrange(p);z.extend(c*pow(t,j,p)%p for j in range(h+1))
  for lam in eval_reg:z.append(G.randrange(p)if lam==t else 0)
  dr=comb(D,z,v,p);ei=comb(J,rnd(e0),v,p)
  F=add(comb(f,w,v,p),mat([t],comb(g,w,v,p),p),p=p)
  P.append(add(mat([1,t],add(dr,ei,F,p=p),p),mat([G.randrange(p)],comb(X,z,2*v,p),p),p=p))
  R.append(z);O.append(mat([1,t],w,p))
 rel=kernel(list(map(list,zip(*(x+y for x,y in zip(R,O))))),len(R),p)
 T=[comb(P,c,2*v,p)for c in rel]
 Z=X+[mat([0,1],D[o+h],p)for h,o in blocks]+[mat([0,1],a,p)for a in g]
 Z += [mat(a,b,p)for a,b in product(([1,0],[0,1]),J)]
 assert rank(Z+T,p)==rank(Z,p)
 bound=d+(d-v)+k+2*e0
 assert rank(T,p)<=bound
 return len(rel),rank(T,p)
def check_width():
 g=[width(b)for b in range(1,65)]
 emit(exact_witnesses=len(g),coefficients=sum(c for _,c in g),largest_terms=g[-1][0])
 for p in (2,3,5,7):
  f=[run_canonical(p,2212026+11*i)for i in range(36)]
  emit(field=p,instances=len(f),relations=sum(r for r,_ in f),maximum_cross_rank=max(c for _,c in f))

def trial(p,seed):
 G=Random(seed);v=G.randrange(1,8);k=G.randrange(1,5);e0=G.randrange(4)
 rnd=lambda n:[G.randrange(p)for _ in range(n)]
 table=[];D=[rnd(v)for _ in range(2*v)];F=[rnd(v)for _ in range(k)]
 H=[rnd(v)for _ in range(k)];E=[rnd(v)for _ in range(e0)]
 for _ in range(2*v+2*k+12):
  t=G.randrange(p);b=rnd(v);w=rnd(k);s=G.randrange(p);c=rnd(e0)
  R=mat([1,t],b,p)
  d=comb(D,R,v,p);f=comb(F,w,v,p);g=comb(H,w,v,p);e=comb(E,c,v,p)
  P=add(mat([s],R,p),mat([1,t],add(d,e,f,mat([t],g,p),p=p),p),p=p)
  table.append(dict(t=t,w=w,R=R,P=P,Z=mat([1,t],R,p),G=mat([1,t],d,p),
                    F=mat([1,t],add(f,mat([t],g,p),p=p),p)))
 cols=[u["R"]+mat([1,u["t"]],u["w"],p)for u in table]
 null=kernel(list(zip(*cols)),len(table),p)
 Zsp=[];Fsp=[]
 for c in null:
  z=comb([u["Z"] for u in table],c,4*v,p)
  assert not any(z[:3*v])
  ze=z[2*v:]
  dsum=comb([u["G"]for u in table],c,2*v,p)
  assert dsum==mat([0,1],comb(D,ze,v,p),p)
  d=sum(c)
  w2=comb([mat([u["t"]**2],u["w"],p)for u in table],c,k,p)
  fsum=comb([u["F"]for u in table],c,2*v,p)
  assert fsum==mat([0,1],comb(H,w2,v,p),p)
  Zsp.append(ze);Fsp.append(fsum)
 X=[u["R"]for u in table]
 dr=rank(X,p)-rank([u[:v]for u in X],p)
 assert rank(Zsp,p)<=dr and rank(Fsp,p)<=k
 return len(null),rank(Zsp,p),rank(Fsp,p)
def check_symmetry():
 for p in (2,3,5,7):
  R=[trial(p,276213+i*11)for i in range(55)]
  print(json.dumps(dict(field=p,fixtures=len(R),relations=sum(t[0]for t in R),
                        largest_symmetric_rank=max(t[1]for t in R),
                        largest_quadratic_rank=max(t[2]for t in R)),sort_keys=True))

def terms(b):
 T=[(1,(((2*i,1),),((2*j,1),),((2*(2*j+i),1),)))for i,j in product(range(2),range(b))]
 for u in range(0,b-1,2):
  for A,B,C in STR:
   T.append((1,(tuple(A.items()),cole(B,lambda j:2*(u+j%2)+1-j//2),
             cole(C,lambda j:2*(2*u+j)+1))))
 if b%2:
  j=b-1
  for i,d in product(range(2),repeat=2):
   T.append((1,(((2*i+d,1),),((2*j+1-d,1),),((2*(2*j+i)+1,1),))))
 return T
def inv(M,p):
 n=len(M);A=[x[:]+[int(i==j)for j in range(n)]for i,x in enumerate(M)]
 for j in range(n):
  k=next((k for k in range(j,n)if A[k][j]%p),None)
  assert k is not None
  A[k],A[j]=A[j],A[k];w=pow(A[j][j]%p,-1,p)
  A[j]=[(w*x)%p for x in A[j]]
  for k in range(n):
   if k!=j and A[k][j]:
    w=A[k][j];A[k]=[(x-w*y)%p for x,y in zip(A[k],A[j])]
 return [x[n:]for x in A]
def expand(T,p):
 M=defaultdict(int)
 for a,b,c in T:
  for (i,x),(j,y),(l,z)in product(a,b,enumerate(c)):M[i,j,l]=(M[i,j,l]+x*y*z)%p
 return {t:v for t,v in M.items()if v}
def run(T,a,b,p,seed):
 G=Random(seed);n=a*b;F=[];lo={}
 # Insert one cancelling decoder-shift pair per low product. All
 # perturbed terms still compute the original unmodified tensor.
 for w,(A,B,C)in T:
  c=[0]*(2*n)
  for j,v in C:c[j]=w*v
  if any(c[::2]):
   assert sum(x!=0 for x in c[::2])==1 and not any(c[1::2])
   weights=[G.randrange(p)for _ in range(n)]
   V=[v for j in range(n) for v in (c[2*j],weights[j])]
   Z=[v for j in range(n) for v in (0,-weights[j])]
   F+=[(A,B,V),(A,B,Z)]
  else:F.append((A,B,c))
 G.shuffle(F)
 # Select the nonzero low-decoder columns and invert their matrix.
 I=[i for i,T0 in enumerate(F)if any(T0[2][::2])]
 assert len(I)==n
 L=[F[i][2][::2] for i in I];H=[F[i][2][1::2] for i in I]
 D=inv(L,p)
 # For each high slice subtract the unique combination of low
 # slices agreeing with its coefficients on the selected labels.
 # Here R=inv(L)*H, columns = independent high decoders.
 R=[[sum(x*y for x,y in zip(u,v))%p for v in zip(*H)]for u in D]
 Y=[]
 for i,(A,B,C) in enumerate(F):
  c=[(C[2*j+1]-sum(C[2*h]*R[h][j]for h in range(n)))%p for j in range(n)]
  if i in I:assert not any(c)
  elif any(c):Y.append((A,B,c))
 z=expand(Y,p);x=expand(F,p)
 for i,j,u in product(range(2*a),range(2*b),range(n)):
  expected=int(i//2==u%a and j//2==u//a and i%2+j%2==1)
  if i%2==j%2==0:expected-=R[(j//2)*a+(i//2)][u]
  assert z.get((i,j,u),0)==expected%p
  assert x.get((i,j,2*u),0)==int(i//2==u%a and j//2==u//a and i%2+j%2==0)
  assert x.get((i,j,2*u+1),0)==int(i//2==u%a and j//2==u//a and i%2+j%2==1)
 # Converse: append low products and use decoder R to undo the
 # low-low change. Check all coefficients again.
 Y2=[(A,B,[v for u in C for v in (0,u)])for A,B,C in Y]
 for j,i in product(range(b),range(a)):
  h=j*a+i
  Y2.append((((2*i,1),),((2*j,1),),[v for u in range(n) for v in (int(u==h),R[h][u])]))
 assert expand(Y2,p)==x
 return 2*a*2*b*2*n,sum(x!=0 for L in R for x in L)
def check_disturbance():
 for p in (2,3,5,7):
  g=[run(terms(b),2,b,p,37+b)for b in range(1,13)]
  assert all(c>0 for _,c in g)
  print(json.dumps(dict(field=p,fixtures=len(g),verified_tensor_coefficients=sum(i for i,_ in g),
                        nonzero_disturbance_entries=sum(j for _,j in g)),sort_keys=True))

if __name__=="__main__":
 check_width();check_symmetry();check_disturbance()
