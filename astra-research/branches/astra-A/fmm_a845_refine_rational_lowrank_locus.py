"""Refine each rational scalar contraction leaf by an exactly split minor and certify terminal leaves."""
import argparse,collections,itertools,json,math,random,time
from fractions import Fraction as Q
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=75);p.add_argument('--attempt-minors',type=int,default=24);A=p.parse_args()
raw=[list(map(int,s.split()))for s in open('FMM-A841-ternary-atlas-free-rank13-input.txt')]
d,e,f,n=raw[0];T=raw[1:]
Y=[[[sum(t[i]*t[d+j]*t[d+e+k]for t in T)for j in range(e)]for i in range(d)]for k in range(f)]
F=json.load(open('FMM-A843-scalar-lowrank-symbolic-cover-prime0.json'))
rng=random.Random(1379853);deadline=time.monotonic()+A.seconds
def canonical(B):
 if not B:return ()
 R,_=sp.Matrix(B).rref()
 return tuple(tuple(Q(x)for x in v)for v in R.tolist()if any(v))
def vals(B):
 L=[]
 for v in B:
  c=math.lcm(*(x.denominator for x in v));z=[int(x*c)for x in v]
  L.append([[sum(x*Y[k][i][j]for k,x in enumerate(z))for j in range(e)]for i in range(d)])
 return L
def ev(W,t):
 return [[sum(x*V[i][j]for x,V in zip(t,W))for j in range(e)]for i in range(d)]
def grid(d,h):
 if d==0:yield ();return
 for a in range(h+1):
  for w in grid(d-1,h-a):yield (a,*w)
def chosen_minor(X,k):
 I=list(range(d));J=list(range(e));rng.shuffle(I);rng.shuffle(J)
 R0=[]
 for i in I:
  if flint.nmod_mat([[X[h][j]for j in J]for h in R0+[i]],1009).rank()>len(R0):R0.append(i)
  if len(R0)==k:break
 if len(R0)!=k:return None
 R1=[]
 for j in J:
  if flint.nmod_mat([[X[h][l]for l in R1+[j]]for h in R0],1009).rank()>len(R1):R1.append(j)
  if len(R1)==k:break
 assert len(R1)==k
 return tuple(sorted(R0)),tuple(sorted(R1))
def facet(B,w):
 j=next(i for i,x in enumerate(w)if x)
 C=[]
 for i in range(len(B)):
  if i==j:continue
  C.append(tuple(x-y*Q(w[i])/Q(w[j])for x,y in zip(B[i],B[j])))
 return canonical(C)
stats=collections.Counter();out=[]
for scope in F['result']:
 r=scope['rank'];d0=r+1,;d0=d0[0]
 roots=[canonical([[Q(x)for x in v]for v in B])for B in scope['bases']]
 seen=set();verified=[];stuck=[];rules=[];pending=list(roots)
 while pending:
  if time.monotonic()>deadline:break
  B=pending.pop()
  if B in seen:continue
  seen.add(B)
  W=vals(B);k=len(B)
  # Newton multivariate interpolation grid, complete for all (r+1)-minors simultaneously.
  P=[tuple(rng.randrange(-4,5)for _ in range(k))for _ in range(3)]
  P.extend(grid(k,d0))
  witness=[]
  for t in P:
   X=ev(W,t);stats[r,'grid_evals']+=1
   if flint.fmpz_mat(X).rank()>r:
    witness.append(X)
    if len(witness)>=3:break
  if not witness:
   verified.append(B);continue
  S=sp.symbols(f'x:{k}');S0=sp.Matrix(d,e,lambda i,j:sum(x*V[i][j]for x,V in zip(S,W)))
  done=None;used=set()
  for a0 in range(A.attempt_minors):
   J=chosen_minor(witness[a0%len(witness)],d0)
   if J is None or J in used:continue
   used.add(J);I,K=J
   v=S0.extract(I,K).det(method='domain-ge')
   if not v:continue
   c,G=sp.factor_list(v,*S)
   if not G or any(sp.Poly(t,*S).total_degree()!=1 for t,m in G):continue
   D0=[tuple(Q(sp.Poly(t,*S).coeff_monomial(z))for z in S)for t,m in G]
   done=(J,D0);break
  if done is None:
   stuck.append(B);continue
  J,D0=done
  # The integral-scaled vectors W were parametrized by scaled basis rows.
  BX=[tuple(x*math.lcm(*(y.denominator for y in v))for x in v)for v in B]
  child=[facet(BX,q)for q in D0]
  assert all(len(q)<len(B)for q in child)
  rules.append(dict(root=B,minor=J,linear_factors=D0,children=child))
  pending.extend(child)
 print('rank',r,'union roots',len(roots),'verified leaves',len(verified),
  'dimensions',dict(collections.Counter(map(len,verified))), 'unresolved',len(stuck),
  'pending',len(pending),'split rules',len(rules),'grid evaluations',stats[r,'grid_evals'],flush=True)
 out.append(dict(rank=r,roots=roots,certified=verified,unresolved=stuck,pending=pending,rules=rules,
   grid_count=stats[r,'grid_evals']))
 if pending:break
with open('FMM-A845-rational-scalar-lowrank-locus.json','x')as file:
 json.dump(dict(result=out),file,separators=(',',':'),default=str);file.write('\n')
