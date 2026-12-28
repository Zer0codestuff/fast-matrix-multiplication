from fractions import Fraction as F
import random,itertools,json,math
R=random.Random(741)
out=dict(cyclic_tuples=0,threshold_positions=0,blowup_boxes=0,lex_positions=0,lex_instances=[],rational_guards=0)
def prefix3(weights):
 n=len(weights[0]);f=[[[0]*(n+1) for _ in range(n+1)] for _ in range(n+1)]
 for i in range(1,n+1):
  for j in range(1,n+1):
   for k in range(1,n+1):
    f[i][j][k]=int(weights[0][i-1]+weights[1][j-1]+weights[2][k-1]<=0)+f[i-1][j][k]+f[i][j-1][k]+f[i][j][k-1]-f[i-1][j-1][k]-f[i-1][j][k-1]-f[i][j-1][k-1]+f[i-1][j-1][k-1]
 return f
def density(w):
 n=len(w[0]);p=prefix3(w)
 return max(F(p[i][j][k],i+j+k) for i in range(1,n+1) for j in range(1,n+1) for k in range(1,n+1))
for d in range(3,6):
 for r in range(2,7):
  w=[[R.randrange(-17,18) for _ in range(r)] for _ in range(d-1)]
  w.append([-sum(w[i][j] for i in range(d-1)) for j in range(r)])
  P=0
  for x in itertools.product(range(r),repeat=d):
   totals=[sum(w[i][x[(i+h)%d]] for i in range(d)) for h in range(d)]
   assert sum(totals)==0 and min(totals)<=0
   P+=totals[0]<=0;out["cyclic_tuples"]+=1
  assert d*P>=r**d
for r in range(2,8):
 for s in (2,3):
  a=[[R.randrange(-7,8) for _ in range(r)] for _ in range(2)]
  a.append([-a[0][j]-a[1][j]-R.randrange(5) for j in range(r)])
  b=[v[:] for v in a];b[0]=[-a[1][j]-a[2][j] for j in range(r)]
  for p in itertools.product(range(r),repeat=3):
   assert sum(b[i][p[i]] for i in range(3))>0 or sum(a[i][p[i]] for i in range(3))<=0
   out["threshold_positions"]+=1
  a=list(map(sorted,a));b=list(map(sorted,b))
  assert density(b)<=density(a)
  aa=[[x for x in v for _ in range(s)] for v in a]
  assert density(aa)==density(a)*s*s
  out["blowup_boxes"]+=(r*s)**3
for r in (3,6,9,12,18,24,36,60):
 w=[[(-2 if (h-1)%3==i else 1)*7**h for h in range(1,r+1)] for i in range(3)]
 for p in itertools.product(range(1,r+1),repeat=3):
  m=max(p)
  if p.count(m)==1:
   j=p.index(m);assert (sum(w[i][p[i]-1] for i in range(3))<=0)==(j==(m-1)%3)
  out["lex_positions"]+=1
 c=density(list(map(sorted,w)))/(r*r)
 assert c>=F(1,9)
 out["lex_instances"].append([r,str(c)])
x=F(427,500)
f=lambda x:-F(5,12)*x*x+F(3,4)*x-F(1,4)+1/(36*x)
fp=lambda x:-F(5,6)*x+F(3,4)-1/(36*x*x)
assert fp(x)>0 and f(x)+fp(x)*(1-x)<F(149,1250)
assert f(F(1,2))<F(149,1250)
assert -F(5,6)+1/(18*F(1,2)**3)<0
assert fp(F(854,1000))>0>fp(F(855,1000))
out["rational_guards"]=4
print(json.dumps(out,sort_keys=True,indent=2))
