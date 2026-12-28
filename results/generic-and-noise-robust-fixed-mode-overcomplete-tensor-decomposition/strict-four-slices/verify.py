import json, random
p=10007
def rr(m,n,rng): return [[rng.randrange(p) for j in range(n)] for i in range(m)]
def eye(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def tr(a):return list(map(list,zip(*a)))
def mul(a,b):return [[sum(x*y for x,y in zip(r,c))%p for c in zip(*b)] for r in a]
def sub(a,b):return [[(x-y)%p for x,y in zip(r,s)] for r,s in zip(a,b)]
def rref(a):
 a=[r[:] for r in a]; m=len(a); n=len(a[0]); piv=[];k=0
 for j in range(n):
  i=next((i for i in range(k,m) if a[i][j]),None)
  if i is None:continue
  a[k],a[i]=a[i],a[k]; d=pow(a[k][j],-1,p);a[k]=[x*d%p for x in a[k]]
  for i in range(m):
   if i!=k and a[i][j]:
    d=a[i][j];a[i]=[(x-d*y)%p for x,y in zip(a[i],a[k])]
  piv.append(j);k+=1
  if k==m:break
 return a,piv
def rank(a): return len(rref(a)[1])
def null(a):
 r,piv=rref(a); n=len(a[0]); out=[]
 for j in range(n):
  if j not in piv:
   v=[0]*n;v[j]=1
   for i,k in enumerate(piv):v[k]=-r[i][j]%p
   out.append(v)
 return tr(out) if out else [[] for _ in range(n)]
def inv(a):
 n=len(a); r,piv=rref([x+y for x,y in zip(a,eye(n))]); assert piv==list(range(n));return [x[n:] for x in r]
def cols(a,s):return [[r[i] for i in s] for r in a]
def top(a,n):return [r[:n] for r in a[:n]]


def zeros(m,n):return [[0]*n for _ in range(m)]
def add(a,b):return [[(x+y)%p for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(a,c):return [[x*c%p for x in r] for r in a]
def hcat(*bs):return [sum(rs,[]) for rs in zip(*bs)]
def diag(*bs):
 n=sum(map(len,bs));a=zeros(n,n);i=0
 for b in bs:
  for j,r in enumerate(b): a[i+j][i:i+len(b)]=r
  i+=len(b)
 return a
def join(a,b,c,d):return [r+s for r,s in zip(a,b)]+[r+s for r,s in zip(c,d)]
def at(a,I,J):return [[a[i][j] for j in J] for i in I]
def com(a,b):return sub(mul(a,b),mul(b,a))
def colbasis(a):return cols(a,rref(a)[1])
def intersect_columns(bs):
 return null(tr(hcat(*(null(tr(b)) for b in bs))))
def colspace_equal(a,b):return rank(a)==rank(b)==rank(hcat(a,b))
def from_diag(G,h):
 a=list(h);H=inv(G)
 return mul([[x*a[j]%p for j,x in enumerate(row)] for row in G],H)
def check_pencil(As,i,k):
 j,l=[x for x in range(3) if x!=i]
 C0=com(As[i],As[j]);C1=com(As[i],As[l])
 assert rank(C0)==rank(C1)==2*k
 samples=[add(C0,scale(C1,s)) for s in range(1,k+2)]
 assert all(rank(c)==2*k for c in samples)
 X=intersect_columns(samples);Y=intersect_columns(list(map(tr,samples)))
 assert rank(X)==rank(Y)==k
 return X,Y,C0,C1,k+3
def poly_kernel_coeffs(A,B,d):
 # all vectors of degree <=d with (A+sB) v(s)=0 via exact coefficient equations.
 n=len(A); rows=zeros(n*(d+2),n*(d+1))
 for l in range(d+1):
  for i in range(n):
   for j in range(n):
    rows[n*l+i][n*l+j]=A[i][j]
    rows[n*(l+1)+i][n*l+j]=B[i][j]
 K=null(rows);return hcat(*(K[n*l:n*(l+1)] for l in range(d+1)))
def witness(k,pad,i):
 r=3*k+1;n=2*k+1
 K=[[pow(x,j,p) for j in range(k)] for x in range(1,r+1)]
 E=null(tr(K));G=hcat(E,K)
 assert rank(G)==r and mul(tr(E),K)==zeros(n,k)
 exps=[0]*3;j,l=[x for x in range(3) if x!=i]
 exps[i]=k;exps[j]=2*k;exps[l]=2*k+1
 Z=[from_diag(inv(G),[pow(x,e,p) for x in range(1,r+1)]) for e in exps]
 if pad:
  idx=list(range(n))+list(range(r,r+pad))+list(range(n,r))
  Z=[at(diag(a,scale(eye(pad),7+m)),idx,idx) for m,a in enumerate(Z)]
  n+=pad
 A=[top(z,n) for z in Z];X,Y,C0,C1,count=check_pencil(A,i,k)
 actualX=at(Z[i],range(n),range(n,n+k))
 actualY=at(Z[i],range(n,n+k),range(n))
 assert colspace_equal(X,actualX) and colspace_equal(Y,tr(actualY))
 # degree-k coefficient null polynomials already generate the full annihilator for this witness
 coeff=poly_kernel_coeffs(tr(C0),tr(C1),k)
 assert colspace_equal(null(tr(coeff)),X)
 coeff=poly_kernel_coeffs(C0,C1,k)
 assert colspace_equal(null(tr(coeff)),Y)
 return count
def lsolve(A,B):
 m=len(A);n=len(A[0])
 J=rref(tr(A))[1]; assert len(J)==n
 out=mul(inv([A[i] for i in J]),[B[i] for i in J])
 assert mul(A,out)==B
 return out
def rsolve(A,B): # solve X A=B
 return tr(lsolve(tr(A),tr(B)))
def reconstruct(A,k):
 t=len(A);n=len(A[0]);Bs=[]
 for i in range(3):
  B,_,C0,C1,_=check_pencil(A,i,k);Bs.append(B)
 products={}
 for i in range(3):
  for j in range(i+1,3):
   q=lsolve(hcat(Bs[i],Bs[j]),com(A[i],A[j]))
   products[(i,j)]=scale(mul(Bs[i],q[:k]),-1)
   products[(j,i)]=mul(Bs[j],q[k:])
 X=[Bs[0],None,None];Y=[None,None,None]
 Y[1]=lsolve(X[0],products[0,1]);Y[2]=lsolve(X[0],products[0,2])
 X[1]=rsolve(Y[2],products[1,2]);X[2]=rsolve(Y[1],products[2,1])
 Y[0]=lsolve(X[1],products[1,0])
 aa=[None,None,None]
 for j in (1,2):
  q=lsolve(hcat(X[0],X[j]),sub(mul(A[j],X[0]),mul(A[0],X[j])))
  if aa[0] is not None:assert aa[0]==scale(q[k:],-1)
  aa[j]=q[:k];aa[0]=scale(q[k:],-1)
 P=[tr(null(tr(X[i]))) for i in (0,1)]
 for q in range(3,t):
  rhs=[rsolve(Y[i],mul(P[i],com(A[i],A[q]))) for i in (0,1)]
  Xq=lsolve(P[0]+P[1],rhs[0]+rhs[1])
  Yq=lsolve(X[0],sub(mul(Xq,Y[0]),com(A[0],A[q])))
  aq=lsolve(X[0],add(sub(mul(A[q],X[0]),mul(A[0],Xq)),mul(Xq,aa[0])))
  X.append(Xq);Y.append(Yq);aa.append(aq)
 Z=[join(a,x,y,b) for a,x,y,b in zip(A,X,Y,aa)]
 assert all(com(z,w)==zeros(n+k,n+k) for z in Z for w in Z)
 return Z
def cp(Z,n,ds):
 r=len(Z[0]);sumz=[zeros(n,n) for _ in range(len(Z)+1)]
 for i,lam in enumerate(ds[0]):
  M=sub(Z[0],scale(eye(r),lam));x=null(M);y=tr(null(tr(M)))
  assert len(x[0])==len(y)==1;d=mul(y,x)[0][0];assert d
  P=top(scale(mul(x,y),pow(d,-1,p)),n);assert rank(P)==1
  for a,z in zip(ds,Z):
   assert mul(z,x)==scale(x,a[i]) and mul(y,z)==scale(y,a[i])
  for j,a in enumerate([1]+[d[i] for d in ds]):
   sumz[j]=add(sumz[j],scale(P,a))
 assert sumz==[eye(n)]+[top(z,n) for z in Z]
 return r
witnesses=0;samples=0;cp_terms=0;end2end=0
for k in range(1,7):
 for pad in (0,1,3):
  for i in range(3):
   samples+=witness(k,pad,i);witnesses+=1
for k in range(1,7):
 for n in (2*k+1,2*k+2,3*k):
  for t in (3,5):
   rng=random.Random(137+n*100+k*3+t);r=n+k
   while True:
    G=rr(r,r,rng)
    if rank(G)==r:break
   ds=[list(range(1,r+1))]+[rr(1,r,rng)[0] for _ in range(t-1)]
   planted=[from_diag(G,d) for d in ds]; A=[top(z,n) for z in planted]
   Z=reconstruct(A,k)
   cp_terms+=cp(Z,n,ds);end2end+=1
print(json.dumps(dict(prime=p,analytic_witness_cases=witnesses,rank_sample_checks=samples,end_to_end_cases=end2end,certified_cp_terms=cp_terms),sort_keys=True))

