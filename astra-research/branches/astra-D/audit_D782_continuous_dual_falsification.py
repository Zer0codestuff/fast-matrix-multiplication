#!/usr/bin/env python3
"""Wide real quaternion sample; rationalize counterexample/support if possible."""
exec(open('audit_D782_conjugation_invariant_amplitude_dual.py').read().partition('vv=np.array')[0])
rng=np.random.default_rng(413)
def l(a):
 w,x,y,z=a.T
 return np.stack((w,-x,-y,-z,x,w,-z,y,y,z,w,-x,z,-y,x,w),axis=-1).reshape(-1,4,4)
def r(a):
 w,x,y,z=a.T
 return np.stack((w,-x,-y,-z,x,w,z,-y,y,-z,w,x,z,y,-x,w),axis=-1).reshape(-1,4,4)
def inv_(a,b,c):
 out=[]
 for p in match:
  q=['?']*6
  for i,(l,r) in enumerate(p):q[l]=q[r]=chr(97+i)
  z=''.join(q)
  out.append(np.einsum(f'n{z[0:2]},n{z[2:4]},n{z[4:6]}->n',a,b,c,optimize=True))
 return np.stack(out,axis=-1)
val=[]
tests=[]
for e,d in [(0,0),(0,1),(1,0),(1,1)]:
 for k in range(10):
  a,b,c,j=rng.normal(size=(4,8000,4))
  for w in (a,b,c,j):w/=np.linalg.norm(w,axis=1)[:,None]
  A1=l(a)@r(b);B1=l(c)@r(j)
  if e:A1*=np.array([1,-1,-1,-1])[None,None,:]
  if d:B1*=np.array([1,-1,-1,-1])[None,None,:]
  val.append(inv_(A1,B1,np.swapaxes(A1@B1,1,2)))
  tests.extend(zip(a,b,c,j,[(e,d)]*len(a)))
V=np.concatenate(val)
H=V @ A; G=V @ D
G0=np.array([list(x[0]) for x in sample]) @ D/256
H0=np.array([list(x[0]) for x in sample]) @ A/256
res=linprog(np.zeros(len(p)), A_ub=-np.concatenate((G,G0)), b_ub=np.concatenate((H,H0)), bounds=[(None,None)]*len(p),method='highs')
print('sample',len(V),'status',res.message)
if res.success:
 print('free',res.x)
else:
 # Restrict to a small random subsample in joint certificate solve.
 choose=rng.choice(len(H),size=20000,replace=False)
 S0=np.vstack((G[choose].T,H[choose]))
 f=linprog(np.zeros(len(choose)), A_eq=S0, b_eq=[0]*len(p)+[-1], bounds=(0,None),method='highs')
 print('cert',f.message)
 if f.success:
  ids=[choose[i] for i,x in enumerate(f.x) if x>1e-8]
  print('support',[(int(i),(H[i],G[i].tolist())) for i in ids])
  # rationalize exact unit quaternions by stereographic coords.
  def rational_sphere(x):
   if x[0]<0:return [-v for v in rational_sphere(-x)]
   u=[s.Rational(float(a)/(1+x[0])).limit_denominator(10000) for a in x[1:]]
   q=sum(x*x for x in u)
   return [(1-q)/(1+q),*(2*v/(1+q) for v in u)]
  def qq(a):return tuple(rational_sphere(a))
  def CJ(a):return (a[0],-a[1],-a[2],-a[3])
  def make(a,b,e):
   arr=s.Matrix(4,4,lambda i,j: qmul(qmul(a,tuple(int(k==j) for k in range(4))),b)[i])
   if e:return arr*s.diag(1,-1,-1,-1)
   return arr
  def exact_eval_(a,b,c):
   return [sum(a[x[0],x[1]]*b[x[2],x[3]]*c[x[4],x[5]] for x in p) for p in idx]
  R=[]; how=[]
  for i in ids:
   a,b,c,j,(e,d)=tests[i];a,b,c,j=map(qq,(a,b,c,j))
   aa,bb=make(a,b,e),make(c,j,d)
   R.append(exact_eval_(aa,bb,(aa*bb).T));how.append([e,d,*[[str(x) for x in v] for v in (a,b,c,j)]])
  RR=s.Matrix(R); gr=RR*dirs;hr=RR*base
  # Numeric LP support can have redundant directions in exact arithmetic.
  xx=s.Matrix.vstack(gr.T,hr.T)
  target=s.Matrix([0]*len(p)+[-s.Rational(1,256)])
  ss,params=xx.gauss_jordan_solve(target)
  assert len(params)==0 and all(q>=0 for q in ss)
  assert ss.T*gr==s.zeros(1,len(p)) and (ss.T*hr)[0]==-s.Rational(1,256)
  out={'sample_size':len(H),'exact_counterexample_dual_support':[{'weights':str(w),'orientation_quaternions':y} for w,y in zip(ss,how)],
       'scope':'No conjugation-invariant nonnegative certificate determining per-atom mass <=1/64 with equality at the identity of the quaternion formula.'}
  Path('audit-D782-continuous-dual-falsification.json').write_text(json.dumps(out,indent=2)+'\n')
  print(json.dumps(out))
