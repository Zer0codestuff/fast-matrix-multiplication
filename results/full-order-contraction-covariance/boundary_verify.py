from fractions import Fraction as F
from itertools import product
import random,json
rng=random.Random(16244)
stats=dict(nodes=0,full_covariance_entries=0,boundary_gram_entries=0,projected_entries=0,weighted_roots=0,sketch_draws=0,sparse_reset_entries=0,correlated_state_checks=0)
def zeros(n,m=None):return [[F(0)]*(n if m is None else m) for _ in range(n)]
def add(*A):
 return [[sum(a[i][j] for a in A) for j in range(len(A[0][0]))] for i in range(len(A[0]))]
def sc(t,A):return [[t*x for x in row] for row in A]
def tr(A):return sum(A[i][i] for i in range(len(A)))
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def out(x,y=None):
 if y is None:y=x
 return [[a*b for b in y] for a in x]
def kron(A,B):
 return [[a*b for a in ra for b in rb] for ra in A for rb in B]
def transpose(A):return list(map(list,zip(*A)))
def mv(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]
def mm(A,B):return [mv(transpose(B),row) for row in A]
def push(A,B,terms,n):
 R=zeros(n)
 for i,j,k,c in terms:
  for a,b,z,d in terms:
   R[k][z]+=c*d*A[i][a]*B[j][b]
 return R
def apply(x,y,terms,n):
 z=[F(0)]*n
 for i,j,k,c in terms:z[k]+=x[i]*y[j]*c
 return z
def dense_terms(J,u,v):
 return [(i,j,k,x) for k,row in enumerate(J) for i in range(u) for j in range(v) if (x:=row[i*v+j])]
def partial(A,e,d):
 return [[sum(A[i*d+j][i*d+k] for i in range(e)) for k in range(d)] for j in range(d)]
def transform(M,V,g):
 K=kron(V,eye(g))
 return mm(mm(K,M),transpose(K))
def mulvec(V,x,e,g):return mv(kron(V,eye(g)),x)
def nonmean(A,B,C,D,L,n):
 # A,B = mean Grams, C,D consumed covariance Grams
 return add(push(C,B,L,n),push(A,D,L,n),push(C,D,L,n))
def prod(xs):
 z=1
 for x in xs:z*=x
 return z
def tuples(ds):return list(product(*(range(d) for d in ds)))
def smallvec(n):return [F(rng.randint(-2,2),rng.choice([1,2])) for _ in range(n)]
def smallmat(n,m):return [smallvec(m) for _ in range(n)]
def boundary_terms(edges, dims, left, right, boundary):
 Lt=tuples([dims[i] for i in left]);Rt=tuples([dims[i] for i in right]);Ot=tuples([dims[i] for i in boundary])
 oi={x:i for i,x in enumerate(Ot)}
 common=set(left)&set(right)
 term=[]
 for j,s in enumerate(Lt):
  L=dict(zip(left,s))
  for k,t in enumerate(Rt):
   R=dict(zip(right,t))
   if any(L[i]!=R[i] for i in common):continue
   u={**L,**R}
   term.append((j,k,oi[tuple(u[i] for i in boundary)],F(1)))
 return len(Lt),len(Rt),len(Ot),term
def expand(terms,dl,dr,du,el,er):
 return [(i*dl+a,j*dr+b,(i*er+j)*du+c,w) for i in range(el) for j in range(er) for a,b,c,w in terms]
def combined(bt,jt,dl,dr,du):
 return [(i*dl+a,j*dr+b,k*du+c,w*t) for i,j,k,w in jt for a,b,c,t in bt]
def run_case(edges,dims,ext,tree,case):
 def recurse(node):
  leaf=isinstance(node,int)
  S={node} if leaf else None
  if leaf:
   bd=tuple(i for i,(a,b) in enumerate(edges) if (a in S)!=(b in S))
   g=prod(dims[i] for i in bd);e=ext[node]
   x=smallvec(e*g); M=out(x);Cx=zeros(e*g);P=partial(M,e,g);C=zeros(g)
   b=2;V=smallmat(b,e);K=mm(V,transpose(V));q=mulvec(V,x,e,g);CP=zeros(b*g)
  else:
   l=recurse(node[0]);r=recurse(node[1])
   S=l['S']|r['S']
   bd=tuple(i for i,(a,b) in enumerate(edges) if (a in S)!=(b in S))
   dl,dr,g,bt=boundary_terms(edges,dims,l['bd'],r['bd'],bd)
   assert dl==l['g'] and dr==r['g']
   el,er=l['e'],r['e'];e=el*er
   full=expand(bt,dl,dr,g,el,er)
   al,ar=l['a'],r['a']
   x=apply(l['x'],r['x'],full,e*g)
   M=push(add(l['M'],sc(al*tr(l['M']),eye(el*dl))),
          add(r['M'],sc(ar*tr(r['M']),eye(er*dr))),full,e*g)
   Cx=add(M,sc(-1,out(x)))
   P=push(l['P'],r['P'],bt,g)
   Dl=add(l['C'],sc(al*el*tr(add(l['P'],l['C'])),eye(dl)))
   Dr=add(r['C'],sc(ar*er*tr(add(r['P'],r['C'])),eye(dr)))
   C=nonmean(l['P'],r['P'],Dl,Dr,bt,g)
   b=2 if case%2==0 else 1
   J=smallmat(b,l['b']*r['b']);jt=dense_terms(J,l['b'],r['b'])
   K=push(l['K'],r['K'],jt,b)
   V=mm(J,kron(l['V'],r['V']))
   ct=combined(bt,jt,dl,dr,g)
   q=apply(l['q'],r['q'],ct,b*g)
   Dpl=add(l['CP'],sc(al*tr(add(l['P'],l['C'])),kron(l['K'],eye(dl))))
   Dpr=add(r['CP'],sc(ar*tr(add(r['P'],r['C'])),kron(r['K'],eye(dr))))
   CP=nonmean(out(l['q']),out(r['q']),Dpl,Dpr,ct,b*g)
  assert partial(out(x),e,g)==P
  assert partial(Cx,e,g)==C
  assert partial(M,e,g)==add(P,C)
  assert K==mm(V,transpose(V))
  assert q==mulvec(V,x,e,g)
  assert CP==transform(Cx,V,g)
  a=F(rng.choice([0,1,2]),7)
  # Projected optional reset, including at the actual root.
  Mp=add(M,sc(a*tr(M),eye(e*g)))
  assert partial(Mp,e,g)==add(P,C,sc(a*e*tr(add(P,C)),eye(g)))
  assert transform(add(Cx,sc(a*tr(M),eye(e*g))),V,g)==add(CP,sc(a*tr(add(P,C)),kron(K,eye(g))))
  stats['nodes']+=1;stats['full_covariance_entries']+=(e*g)**2
  stats['boundary_gram_entries']+=g*g;stats['projected_entries']+=(b*g)**2
  return locals()
 R=recurse(tree);assert R['g']==1
 stats['weighted_roots']+=1
# tree, triangle, multiedges, disconnected outer join, mixed order
for i in range(8):
 cases=[([(0,1),(1,2)],[2,2],[2,2,2],(0,(2,1))),
        ([(0,1),(1,2),(2,0)],[2,2,2],[2,1,2],((0,2),1)),
        ([(0,1),(0,1),(2,3)],[2,2,2],[2,1,2,1],((0,2),(1,3))),
        ([(0,1),(1,2),(2,3)],[2,2,2],[1,2,1,2],((0,3),(1,2)))]
 run_case(*cases[i%len(cases)],i)
# Exact local two-factor relative scalar and matrix moment checks, with masked P-P
a=[[F(1),F(2)],[F(-1),F(1)]]
b=[[F(0),F(1)],[F(3),F(-2)]]
# Arbitrary bilinear 2x2 -> 2, actual pair mask with (0,0) excluded.
def join(x,y):return [x[0]*y[1]+x[1]*y[0],x[0]*y[0]-x[1]*y[1]]
v={(i,j):join(a[i],b[j]) if i or j else [F(0),F(0)] for i in range(2) for j in range(2)}
truth=add(*(out(x) for x in v.values()));width=2
total=zeros(2);var=F(0);normal=0
test=[[F(2),F(1)],[F(1),F(2)]]
h=tr(mm(test,truth))
for hashes in product(range(width),repeat=4):
 for signs in product([-1,1],repeat=4):
  z=[[F(0),F(0)] for _ in range(width)]
  for (i,j),val in v.items():
   t=hashes[i]^hashes[2+j]
   for k,x in enumerate(val):z[t][k]+=signs[i]*signs[2+j]*x
  Q=add(*(out(x) for x in z));total=add(total,Q)
  var+=(tr(mm(test,Q))-h)**2;normal+=1
assert sc(F(1,normal),total)==truth
assert var/normal<=F(9,width)*h*h
stats['sketch_draws']+=normal
# CountSketch leaf columns exact unbiased
total=zeros(2);normal=0
for hashes in product(range(2),repeat=2):
 for signs in product([-1,1],repeat=2):
  z=[[F(0),F(0)] for _ in range(2)]
  for i,val in enumerate(a):
   for j,x in enumerate(val):z[hashes[i]][j]+=signs[i]*x
  total=add(total,add(*(out(x) for x in z)));normal+=1
assert sc(F(1,normal),total)==add(*(out(x) for x in a))
stats['sketch_draws']+=normal
# Projected reset factors are sparse K-columns tensor basis; direct bucket vs literal
for _ in range(20):
 bdim=rng.randrange(1,4);g=rng.randrange(1,4);rank=rng.randrange(1,4)
 U=[smallvec(bdim) for i in range(rank)];scale=F(2,3)
 cols=[]
 for u in U:
  for j in range(g):
   cols.append([scale*x*(k==j) for x in u for k in range(g)])
 h=[rng.randrange(4) for _ in cols];s=[rng.choice([-1,1]) for _ in cols]
 dense=[[F(0)]*(bdim*g) for _ in range(4)]
 sparse=[[F(0)]*(bdim*g) for _ in range(4)]
 for i,v in enumerate(cols):
  for j,x in enumerate(v):dense[h[i]][j]+=s[i]*x
 for i,u in enumerate(U):
  for j in range(g):
   k=i*g+j
   for z,x in enumerate(u):sparse[h[k]][z*g+j]+=scale*s[k]*x
 assert dense==sparse
 stats['sparse_reset_entries']+=4*bdim*g
# Correlated child component state F, independent (P,C) and K, two children independent.
# Scalar joins with q-varying means and all positive resets.
def avg(states):return tuple(sum(s[j] for s in states)/len(states) for j in range(len(states[0])))
def scalar_parent(l,r):
 P,C,K,V=l;p,c,k,v=r
 D=C+F(2,7)*(P+C);d=c+F(3,8)*(p+c)
 E=V+F(2,7)*(P+C)*K;e=v+F(3,8)*(p+c)*k
 return P*p,D*p+P*d+D*d,K*k,E*F(3)+F(2)*e+E*e
def states(a):
 # P,C correlated, K independent, V downstream correlated with both
 return [(F(x),F(x*x),F(y),F(a+x*y)) for x in [1,2,5] for y in [1,3,7]]
l=states(2);r=states(1)
assert avg([scalar_parent(x,y) for x in l for y in r])==scalar_parent(avg(l),avg(r))
stats['correlated_state_checks']+=len(l)*len(r)
# Check individual PSD component affine along two ancestors even with G K product.
x=list(avg(l));y=avg(r)
for j in range(4):
 z=x.copy();z[j]+=3;w=x.copy();w[j]+=6
 a0=scalar_parent(scalar_parent(tuple(x),y),y)[3]
 a1=scalar_parent(scalar_parent(tuple(z),y),y)[3]
 a2=scalar_parent(scalar_parent(tuple(w),y),y)[3]
 assert a2-a1==a1-a0>=0
 stats['correlated_state_checks']+=1
print(json.dumps(stats,sort_keys=True))
