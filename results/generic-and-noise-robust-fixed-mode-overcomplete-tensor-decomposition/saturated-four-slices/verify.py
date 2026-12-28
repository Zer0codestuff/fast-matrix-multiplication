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
 aa=[None,None,None];delta=None
 for j in (1,2):
  q=lsolve(hcat(X[0],X[j]),sub(mul(A[j],X[0]),mul(A[0],X[j])))
  if aa[0] is not None:delta=sub(aa[0],scale(q[k:],-1))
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

def det(a):
 a=[r[:] for r in a];n=len(a);v=1
 for j in range(n):
  i=next((i for i in range(j,n) if a[i][j]),None)
  if i is None:return 0
  if i!=j:a[i],a[j]=a[j],a[i];v=-v
  d=a[j][j];v=v*d%p;d=pow(d,-1,p)
  for i in range(j+1,n):
   if a[i][j]:
    c=a[i][j]*d%p
    for l in range(j,n):a[i][l]=(a[i][l]-c*a[j][l])%p
 return v%p
def interp(xs,ys):
 Z=inv([[pow(x,j,p) for j in range(len(xs))] for x in xs])
 return mul(Z,ys)
def rem(poly,f):
 a=poly[:]
 for i in range(len(a)-1,len(f)-2,-1):
  d=a[i]*pow(f[-1],-1,p)%p
  for j in range(len(f)):
   a[i-len(f)+1+j]=(a[i-len(f)+1+j]-d*f[j])%p
 return a[:len(f)-1]
def trim(a):
 while a and not a[-1]:a.pop()
 return a
def gcd(a,b):
 a=trim(a[:]);b=trim(b[:])
 while b:a,b=b,trim(rem(a,b))
 return [x*pow(a[-1],-1,p)%p for x in a]
def addpoly(a,b):
 t=max(len(a),len(b));return [( (a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p for i in range(t)]
def prodpoly(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
 return c
def common_adj(A,B,f):
 n=len(A);xs=[];ys=[];j=0
 while len(xs)<n:
  M=add(A,scale(B,j));d=det(M)
  if d:xs.append(j);ys.append(sum(scale(inv(M),d),[]))
  j+=1
 polys=tr(interp(xs,ys));R=tr([rem(g,f) for g in polys])
 rows=[r[i:i+n] for r in R for i in range(0,n*n,n)]
 return null(rows)
def crosschart(Z,n,k):
 t=len(Z);A=[top(z,n) for z in Z]
 X=[at(z,range(n),range(n,n+k)) for z in Z];Y=[at(z,range(n,n+k),range(n)) for z in Z]
 good=[];bad=[];restr=[]
 for i in range(3):
  j,l=[h for h in range(3) if h!=i]
  C0=com(A[i],A[j]);C1=com(A[i],A[l])
  xs=list(range(k+1))
  fc=[x[0] for x in interp(xs,[[det(hcat(X[i],add(X[j],scale(X[l],s))))] for s in xs])]
  fr=[x[0] for x in interp(xs,[[det(scale(add(Y[j],scale(Y[l],s)),-1)+Y[i])] for s in xs])]
  assert fc[0] and fr[0] and fc[-1] and fr[-1]
  assert gcd(fc,[z*fc[z]%p for z in range(1,len(fc))])==[1]
  assert gcd(fr,[z*fr[z]%p for z in range(1,len(fr))])==[1]
  assert gcd(fc,fr)==[1]
  for s in range(2*k+1):
   assert det(add(C0,scale(C1,s)))==sum(c*pow(s,h,p) for h,c in enumerate(prodpoly(fc,fr)))%p
  U=common_adj(C0,C1,fc);V=common_adj(C0,C1,fr)
  assert rank(U)==k and colspace_equal(U,X[i])
  good.append(U);bad.append(V);restr.append((fc,fr))
 return good,bad,restr
def recover_from_spaces(A,k,Bs):
 t=len(A);n=len(A[0])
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
 aa=[None,None,None];delta=None
 for j in (1,2):
  q=lsolve(hcat(X[0],X[j]),sub(mul(A[j],X[0]),mul(A[0],X[j])))
  if aa[0] is not None:delta=sub(aa[0],scale(q[k:],-1))
  aa[j]=q[:k];aa[0]=scale(q[k:],-1)
 Z=[join(a,x,y,b) for a,x,y,b in zip(A,X,Y,aa)]
 assert all(rank(y)==k for y in Y)
 return Z,all(com(z,w)==zeros(n+k,n+k) for z in Z for w in Z),delta

def bank(k,seed):
 r=3*k;state=seed
 def get():
  nonlocal state
  state=(48271*state+17)%2147483647
  return state%p
 G=[[get() for _ in range(r)] for _ in range(r)]
 ds=[list(range(1,r+1))]+[[get() for _ in range(r)] for _ in range(2)]
 return G,ds

def full_plane(Z,n,k):
 A=[top(z,n) for z in Z];X=[at(z,range(n),range(n,n+k)) for z in Z];Y=[at(z,range(n,n+k),range(n)) for z in Z]
 C12=com(A[0],A[1]);C13=com(A[0],A[2]);C23=com(A[1],A[2])
 count=0
 for a in range(n+1):
  for b in range(n+1):
   C=add(add(C12,scale(C13,a)),scale(C23,b))
   Xu=sub(X[0],scale(X[2],b));Xv=add(X[1],scale(X[2],a))
   Yu=sub(Y[0],scale(Y[2],b));Yv=add(Y[1],scale(Y[2],a))
   assert C==sub(mul(Xv,Yu),mul(Xu,Yv))
   assert det(C)==det(hcat(Xu,Xv))*det(scale(Yv,-1)+Yu)%p
   count+=1
 return count
def charpoly(A):
 n=len(A);B=eye(n);traces=[];coeff=[1]
 for j in range(1,n+1):
  B=mul(B,A);traces.append(sum(B[i][i] for i in range(n))%p)
  coeff.append(-pow(j,-1,p)*sum(coeff[j-i]*traces[i-1] for i in range(1,j+1))%p)
 return coeff[::-1]
def simple(A):
 f=charpoly(A)
 return gcd(f,[i*f[i]%p for i in range(1,len(f))])==[1]
def compose(blocks):
 r=sum(len(zs[0]) for zs,n in blocks);keep=[];rest=[];i=0
 for zs,n in blocks:
  d=len(zs[0]);keep+=list(range(i,i+n));rest+=list(range(i+n,i+d));i+=d
 order=keep+rest
 return [at(diag(*(zs[j] for zs,n in blocks)),order,order) for j in range(3)],len(keep)
def get_case(k,seed=1):
 G,ds=bank(k,seed);return [from_diag(G,d) for d in ds],ds
counts={};plane=0;terms=0
for k in (2,3,4,5):
 n=2*k;Z,ds=get_case(k);A=[top(z,n) for z in Z]
 good,bad,rrr=crosschart(Z,n,k)
 # Check all original pair column candidates have full combined rank.
 for bs in (good,bad):
  assert all(rank(hcat(bs[i],bs[j]))==n for i in range(3) for j in range(i+1,3))
 zz,ok,delta=recover_from_spaces(A,k,good)
 assert ok and delta==zeros(k,k) and simple(zz[0])
 terms+=cp(zz,n,ds)
 zz,ok,delta=recover_from_spaces(A,k,bad)
 if k==2:assert ok and delta==zeros(k,k) and simple(zz[0])
 else:assert delta!=zeros(k,k)
 counts[str(k)]={'wrong_commutes':ok,'alpha_residual_rank':rank(delta)}
 plane+=full_plane(Z,n,k)
# Two-block modular control with disjoint sampled pencil restrictions.
Z3,_=get_case(3);Z4,_=get_case(4)
_,_,f3=crosschart(Z3,6,3)
rng=random.Random(631)
for tries in range(100):
 U=rr(3,3,rng)
 if rank(U)!=3:continue
 Z=[add(add(scale(Z4[0],u[0]),scale(Z4[1],u[1])),scale(Z4[2],u[2])) for u in U]
 try: _,_,f4=crosschart(Z,8,4)
 except AssertionError:continue
 if all(gcd(a,b)==[1] for u,v in zip(f3,f4) for a in u for b in v):break
else:raise AssertionError('no disjoint change')
# The generic wrong-label rank and alpha inconsistency are preserved as proved.
W,n=compose([(Z3,6),(Z,8)]);k=n//2
good,bad,_=crosschart(W,n,k);A=[top(z,n) for z in W]
_,ok,d=recover_from_spaces(A,k,good);assert ok and d==zeros(k,k)
_,ok,d=recover_from_spaces(A,k,bad);assert d!=zeros(k,k)
print(json.dumps(dict(prime=p,base_cases=counts,full_plane_identity_evaluations=plane,planted_cp_terms=terms,mixed_sum_k=k,mixed_wrong_alpha_residual_rank=rank(d)),sort_keys=True))

