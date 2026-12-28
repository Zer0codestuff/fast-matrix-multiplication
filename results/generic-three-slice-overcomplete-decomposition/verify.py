import json, random
p=1009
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

# Literal witness integer arrays, read modulo p. Each is a genuine rational witness as well.
G1=[[864,394,776,911,430,41],[265,988,523,497,414,940],[802,849,310,991,488,366],[597,913,929,223,516,142],[288,143,773,97,633,818],[256,931,545,1006,722,829]]
b1=[616,923,150,317,101,747]
G2=[[864,394,776,911,430,41,265,988,523,497],[414,940,802,849,310,991,488,366,597,913],[929,223,516,142,288,143,773,97,633,818],[256,931,545,1006,722,829,616,923,150,317],[101,747,75,920,870,700,338,483,573,103],[362,444,323,625,655,934,209,989,565,488],[453,886,533,266,63,824,940,561,937,14],[95,736,860,408,727,844,803,684,640,1],[626,505,847,888,341,249,747,333,720,891],[64,195,939,581,227,244,822,990,145,822]]
b2=[556,458,93,82,327,896,520,955,501,111]
G3=[[864,394,776,911,430,41,265,988,523,497,414,940,802,849,310],[991,488,366,597,913,929,223,516,142,288,143,773,97,633,818],[256,931,545,1006,722,829,616,923,150,317,101,747,75,920,870],[700,338,483,573,103,362,444,323,625,655,934,209,989,565,488],[453,886,533,266,63,824,940,561,937,14,95,736,860,408,727],[844,803,684,640,1,626,505,847,888,341,249,747,333,720,891],[64,195,939,581,227,244,822,990,145,822,556,458,93,82,327],[896,520,955,501,111,308,564,298,723,127,560,340,834,944,553],[208,986,818,617,560,601,294,455,93,610,817,394,324,589,247],[297,188,193,841,191,33,627,1004,672,266,487,70,91,695,775],[133,897,153,945,39,862,82,919,716,945,849,553,699,400,857],[722,537,282,534,831,241,869,220,916,695,603,845,972,429,593],[281,461,504,676,656,717,938,1006,812,365,84,332,627,118,498],[601,645,343,865,194,248,16,749,277,119,722,225,380,813,174],[340,436,835,63,103,801,149,875,714,224,46,836,587,649,931]]
b3=[958,547,616,696,75,27,127,650,193,620,850,589,122,400,93]
def zeros(m,n):return [[0]*n for _ in range(m)]
def add(a,b):return [[(x+y)%p for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(a,c):return [[x*c%p for x in r] for r in a]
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
def chart(A,B,k):
 n=len(A);m=2*k
 C=com(A,B); piv=rref(C)[1]; assert len(piv)==m
 U=cols(C,piv); J=rref(tr(U))[1]; Ui=inv([U[i] for i in J]); C0=mul(Ui,[C[i] for i in J])
 Pi=tr(null(tr(U))); Nr=null(C)
 assert mul(U,C0)==C and mul(Pi,U)==zeros(n-m,m) and mul(C,Nr)==zeros(n,n-m)
 Pa=mul(Pi,mul(A,U)); Pb=mul(Pi,mul(B,U))
 La=mul(C0,mul(A,Nr)); Lb=mul(C0,mul(B,Nr))
 if k==1:
  K=null([x+[(-y)%p for y in z] for x,z in zip(Pb,Pa)])
  assert len(K[0])==1
  Xc=K[:m];Zc=K[m:]
  return U,C0,Ui,J,Xc,Zc,None,None
 I=rref(tr(Pa))[1]; Jb=rref(Lb)[1]
 assert len(I)==len(Jb)==m
 R=mul(inv([Pa[i] for i in I]),[Pb[i] for i in I])
 S=scale(mul(cols(La,Jb),inv(cols(Lb,Jb))),-1)
 assert rank(S)==m
 return U,C0,Ui,J,None,None,R,S
def sylvester(R,S):
 m=len(R);n=len(S)
 return [[(int(i==h and j==l)+R[i][h]*S[l][j])%p for h in range(m) for l in range(n)] for i in range(m) for j in range(n)]
def solve(a,b):
 n=len(a); rr,piv=rref([r+[x] for r,x in zip(a,b)])
 assert piv==list(range(n));return [r[-1] for r in rr]
def recover(A,B,k):
 n=len(A);m=2*k
 U,C0,Ui,J,Xc,Zc,R,S=chart(A,B,k)
 if k>1:
  v=solve(sylvester(R,S),[int(i==j) for i in range(m) for j in range(m)])
  E=[v[m*i:m*(i+1)] for i in range(m)]
  assert add(E,mul(mul(R,E),S))==eye(m) and mul(E,E)==E and rank(E)==k
  Xc=colbasis(E);Zc=mul(R,Xc)
 Q=[x+z for x,z in zip(Xc,Zc)]; Qinv=inv(Q)
 X=mul(U,Xc);Z=mul(U,Zc); F=Qinv[:k];G0=Qinv[k:];W=scale(mul(F,C0),-1);Y=mul(G0,C0)
 rhs=sub(mul(B,X),mul(A,Z))
 cand=mul(Qinv,mul(Ui,[rhs[i] for i in J]))
 beta=cand[:k];alpha=scale(cand[k:],-1)
 Ap=join(A,X,Y,alpha);Bp=join(B,Z,W,beta)
 assert com(Ap,Bp)==zeros(n+k,n+k)
 return Ap,Bp,R,S
def planted(G,b,n,shift=0):
 r=len(G);a=[shift+i+1 for i in range(r)];H=inv(G)
 A=mul([[x*a[j]%p for j,x in enumerate(row)] for row in G],H)
 B=mul([[x*b[j]%p for j,x in enumerate(row)] for row in G],H)
 assert com(A,B)==zeros(r,r);return (A,B,n,a,b)
def collate(blocks):
 ap=diag(*(x[0] for x in blocks));bp=diag(*(x[1] for x in blocks))
 keep=[];rest=[];a=[];b=[];i=0
 for aa,bb,n,l1,l2 in blocks:
  keep+=list(range(i,i+n));rest+=list(range(i+n,i+len(aa)));i+=len(aa)
  a+=l1;b+=l2
 idx=keep+rest
 return at(ap,idx,idx),at(bp,idx,idx),len(keep),a,b
def verify_cp(A,B,n,a,b):
 r=len(A);out=[zeros(n,n) for _ in range(3)]
 for lam,mu in zip(a,b):
  M=sub(A,scale(eye(r),lam))
  x=null(M);y=tr(null(tr(M)));assert len(x[0])==len(y)==1
  s=mul(y,x)[0][0]; assert s
  assert mul(B,x)==scale(x,mu) and mul(y,B)==scale(y,mu)
  P=scale(mul(x,y),pow(s,-1,p));P=top(P,n)
  assert rank(P)==1
  for i,t in enumerate([1,lam,mu]):out[i]=add(out[i],scale(P,t))
 assert out==[eye(n),top(A,n),top(B,n)]
 # Compact root-indexed companion output: find a cyclic vector by fixed deterministic search.
 rng=random.Random(655); m=len(A); f=None
 for trial in range(50):
  v=rr(m,1,rng);powers=[v]
  for j in range(m):powers.append(mul(A,powers[-1]))
  K=[[powers[j][i][0] for j in range(m)] for i in range(m)]
  if rank(K)==m:break
 else:raise AssertionError('no cyclic')
 H=inv(K);cc=mul(H,powers[-1]);f=[(-x[0])%p for x in cc]+[1]
 q=[x[0] for x in mul(H,mul(B,v))]
 for lam,mu in zip(a,b):
  # coefficient column for f(x)/(x-lam); divide from high degree downward
  c=[0]*m;c[-1]=1
  for j in range(m-1,0,-1):c[j-1]=(f[j]+lam*c[j])%p
  assert (f[0]+lam*c[0])%p==0
  l=[pow(lam,j,p) for j in range(m)]
  assert sum(q[j]*l[j] for j in range(m))%p==mu
  d=sum(c[j]*l[j] for j in range(m))%p;assert d
  x=mul(K,[[z] for z in c]);y=mul([l],H)
  assert mul(A,x)==scale(x,lam) and mul(y,A)==scale(y,lam)
  assert mul(B,x)==scale(x,mu) and mul(y,B)==scale(y,mu)
 return r
w={1:(G1,b1,5),2:(G2,b2,8),3:(G3,b3,12)}
rs={};witnesses=[]
for k,(G,b,n) in w.items():
 Ap,Bp,N,a,b=planted(G,b,n)
 A,B=top(Ap,n),top(Bp,n)
 Ar,Br,R,S=recover(A,B,k); witnesses.append(verify_cp(Ar,Br,n,a,b))
 if k>1:rs[k]=(R,S)
cross={}
for i in [2,3]:
 for j in [2,3]:
  H=sylvester(rs[i][0],rs[j][1]); rk=rank(H)
  assert rk==4*i*j
  cross[str(i)+'-'+str(j)]=rk
families=0; terms=0; entries=0
for ks in [(1,),(2,),(3,),(2,2),(2,3),(3,2),(3,3),(2,2,2),(2,2,3)]:
 for pad in [0,1,3]:
  blocks=[planted(*w[k],shift=20*i) for i,k in enumerate(ks)]
  for i in range(pad):
   a=20*(len(ks)+i)+1;blocks.append(([[a]],[[a+2]],1,[a],[a+2]))
  A,B,n,a,b=collate(blocks);k=sum(ks)
  Ar,Br,R,S=recover(top(A,n),top(B,n),k)
  assert top(Ar,n)==top(A,n) and top(Br,n)==top(B,n)
  terms+=verify_cp(Ar,Br,n,a,b);families+=1;entries+=(n+k)**2
# Independent generic similarity controls (never used as induction witness).
random_cases=0
for k in range(1,4):
 n=5 if k==1 else 4*k
 for seed in range(3):
  rng=random.Random(731+seed+k*100);r=n+k
  while True:
   G=rr(r,r,rng)
   if rank(G)==r:break
  b=[rng.randrange(p) for _ in range(r)]
  A,B,N,a,b=planted(G,b,n)
  Ar,Br,_,_=recover(top(A,n),top(B,n),k)
  terms+=verify_cp(Ar,Br,n,a,b);random_cases+=1
print(json.dumps(dict(prime=p,witness_terms=witnesses,cross_ranks=cross,direct_sum_cases=families,random_controls=random_cases,certified_cp_terms=terms,commutation_entries=entries),sort_keys=True))

