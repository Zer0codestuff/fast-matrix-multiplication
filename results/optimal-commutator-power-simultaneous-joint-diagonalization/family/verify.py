import sympy as s
import itertools,random,json
from collections import Counter
R=s.Rational; I=s.I; rng=random.Random(3271116); K=Counter()
def norm2(A):return s.expand(sum(s.conjugate(x)*x for x in A))
def eq(a,b,k):
 assert s.expand(a-b)==0,(k,a,b)
 K[k]+=1
def mat(A,B,k):
 assert A.shape==B.shape
 for a,b in zip(A,B):eq(a,b,k)
def le(a,b,k):
 assert s.expand(b-a)>=0,(k,a,b)
 K[k]+=1
def simp(A):return A.applyfunc(s.expand)
def rot(n,z):
 W=s.eye(n)
 for i in range(n-1):
  G=s.eye(n); a,b=rng.choice([(R(3,5),R(4,5)),(R(5,13),R(12,13))]);ph=I if z and i%2==0 else 1
  G[i,i]=G[i+1,i+1]=a;G[i,i+1]=b*ph;G[i+1,i]=-b*s.conjugate(ph);W=simp(W*G)
 return W
for case in range(8):
 n=2+case%2;m=2+(case//2)%2;h=R(1,2+case%3); X=[];Fs=[];labels=[]
 for l in range(m):
  W=rot(n,case==7); hats=[];xs=[]
  for i in range(n):
   a,b=rng.choice([(3,4),(5,12),(0,1),(1,0)]);j=rng.choice([-1,0]);xs.append(h*(j+R(b,a+b))); z=s.sqrt(a*a+b*b);hats.append({j:R(a,z),j+1:R(b,z)})
  X.append(simp(W*s.diag(*xs)*W.conjugate().T))
  keys=sorted({j for D in hats for j,v in D.items() if v});labels.append([max(-1,min(1,h*j)) for j in keys])
  fs=[simp(W*s.diag(*[D.get(j,0) for D in hats])*W.conjugate().T) for j in keys];Fs.append(fs)
  mat(sum([F*F for F in fs],s.zeros(n)),s.eye(n),"single_measurement_completeness")
 paths=list(itertools.product(*[range(len(F)) for F in Fs])); C=[s.zeros(n) for _ in X];M=s.zeros(n); gram=s.zeros(n); Es=[0]*m; frames=[]
 comm=[[norm2(X[i]*X[j]-X[j]*X[i]) for j in range(m)] for i in range(m)]
 def prod(seq):
  L=s.eye(n)
  for F in seq:L=simp(F*L)
  return L
 for ids in paths:
  fs=[Fs[l][j] for l,j in enumerate(ids)];J=prod(fs);gram=simp(gram+J.conjugate().T*J)
  for i in range(m):
   a=labels[i][ids[i]];C[i]=simp(C[i]+a*J.conjugate().T*J);M=simp(M+a*a*J.conjugate().T*J)
   B=simp(a*J-J*X[i]);Es[i]+=norm2(B)
   rhs=prod(fs[i+1:])*(a*s.eye(n)-X[i])*fs[i]*prod(fs[:i])
   for l in range(i):rhs+=prod(fs[l+1:])*(X[i]*fs[l]-fs[l]*X[i])*prod(fs[:l])
   mat(B,rhs,"literal_telescoping_defect")
  for k in range(n):frames.append((simp(J.conjugate().T[:,k]),[labels[i][ids[i]] for i in range(m)],fs,k))
 mat(gram,s.eye(n),"global_isometry")
 le(sum(Es),2*n*m*h*h+32*m*sum(comm[i][j] for i in range(m) for j in range(i))/h**2,"family_dilation_bound")
 def channel(l,A):return simp(sum([F*A*F for F in Fs[l]],s.zeros(n)))
 M2=s.zeros(n)
 for i in range(m):
  A=simp(sum([a*F*F for a,F in zip(labels[i],Fs[i])],s.zeros(n)))
  B=simp(sum([a*a*F*F for a,F in zip(labels[i],Fs[i])],s.zeros(n)))
  for l in range(i-1,-1,-1):A=channel(l,A);B=channel(l,B)
  mat(A,C[i],"physical_channel_C");M2+=B
 mat(M2,M,"physical_channel_M")
 phi0=s.expand(s.trace(M)-sum(norm2(A) for A in C));le(phi0,sum(Es),"frame_defect")
 Q=s.eye(n);r=n
 for trial in range(2):
  if trial:
   WQ=rot(n,case==7)[:,:n-1];Q=simp(WQ*WQ.conjugate().T);r=n-1
  else:WQ=s.eye(n)
  Bs=[simp(Q*A*Q) for A in C];phi=s.expand(s.trace(Q*M)-sum(norm2(A) for A in Bs));ea=ep=0;meas=0;eqprob=0;frm=0
  for u,al,fs,k in frames:
   v=simp(Q*u);t=norm2(v);p=t/r
   # Literal conditional unnormalized path, with initial uniformly chosen physical basis vectors.
   prob=0
   for a in range(r):
    w=WQ[:,a];mass=norm2(w);p1=R(1,r)
    for F in fs:
     w=simp(F*w);massnew=norm2(w)
     if not massnew:p1=0;break
     p1*=massnew/mass;mass=massnew
    if mass:p1*=s.expand(s.conjugate(w[k])*w[k])/mass
    else:p1=0
    prob+=p1
   eq(prob,p,"actual_conditional_path_probability");meas+=prob
   for B,a in zip(Bs,al):frm+=norm2(B*v-a*v)
   if not t:continue
   P=simp(v*v.conjugate().T/t);q=simp(Q-P)
   a=sum(s.expand(norm2(B*v)/t-(v.conjugate().T*B*v)[0]**2/t**2) for B in Bs)
   ph=s.expand(s.trace(q*M)-sum(norm2(q*A*q) for A in C))
   ea+=p*a;ep+=p*ph;eqprob+=p
  eq(meas,1,"path_probability_mass");eq(eqprob,1,"frame_probability_mass");eq(frm,phi,"multiframe_identity")
  le(ea,phi/r,"mean_variance");eq(ep,(1-R(1,r))*phi+ea,"conditional_potential");le(ep,phi,"conditional_nonincrease")
print(json.dumps({"checks":dict(sorted(K.items())),"total":sum(K.values())},sort_keys=True,indent=2))
