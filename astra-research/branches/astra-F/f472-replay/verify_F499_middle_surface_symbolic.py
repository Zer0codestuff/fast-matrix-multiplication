"""Reconstruct bivariate coefficients then prove the two-coordinate middle cover exactly."""
from pathlib import Path
p=Path(__file__).parent
P=p/'verify_F497_middle_line_symbolic.py'
s=P.read_text().split("P=p/'scout_F495_samples")[0]
s=s.replace('x=F(-1);y=F(v)','x=F(u);y=F(v)').replace('U=(1-y)/F(2);V=y*(y-1)/F(2)','U=(-x)*(1-x)*(1-y)/F(4);V=(-y)*(1-x)*(1-y)/F(4)')
exec(compile(s,str(P),'exec'),globals())
from itertools import product
from time import monotonic
def shapes():
 S=set()
 for a in range(5):
  for b in range(5):
   for c in range(max(a,b),a+b+1):
    S.add(tuple((i,j)for i,j in product(range(a+1),range(b+1))if i+j<=c))
 return sorted(S,key=lambda s:(len(s),s))
S=shapes()
C0=[]
for i,l in enumerate(S):
 for j,r in enumerate(S):
  if len(l)+len(r)>45:continue
  C0.append((len(l)+len(r),i,j))
C0.sort()
PS=sorted(set(k for l in S for k in l))
paths=[p/'scout_F495_samples_p7_d70_xbase.json']+sorted(p.glob('scout_F498_samples_p7_d*_slice*.json'))
DD={};disag=0
for path in paths:
 try:A=json.loads(path.read_text())
 except (FileNotFoundError,json.JSONDecodeError):continue
 for row in A:
  xy=row['x'],row['y']
  if xy in DD:
   x=DD[xy]['coords'];y=row['coords']
   disag+=sum(u is not None and v is not None and u!=v for u,v in zip(x,y))
   row['coords']=[v if v is not None else u for u,v in zip(x,y)]
   row['missing']=[i for i,v in enumerate(row['coords'])if v is None]
  DD[xy]=row
print('cross-depth disagreements',disag,flush=True)
data=list(DD.values())
print('data sample counts',len(data),'full',sum(not d['missing']for d in data),flush=True)
pts=[(Q(d['x']),Q(d['y']))for d in data]
tags=data[0]['guessed_square_root_labels']
samp=[{(i,j):x**i*y**j for i,j in PS}for x,y in pts]
k0=min(C0)[0]
fail=[];degree=Counter();cache={}
def fit(j,z):
 Z=[(i,Q(d['coords'][j][z]))for i,d in enumerate(data)if d['coords'][j] is not None]
 key=tuple(Z)
 if key in cache:return cache[key]
 if not any(w for _,w in Z):
  cache[key]=F(0);return cache[key]
 Y=[(samp[i],r)for i,r in Z];n=len(Y)
 for d,a,b in C0:
  if d>=n:break
  A,B=S[a],S[b]
  X,r=M([[y[k]for k in A]+[-v*y[k]for k in B]for y,v in Y]).rref()
  if r!=d-1:continue
  I=[next(j for j in range(d)if X[i,j])for i in range(r)]
  k=next(j for j in range(d)if j not in I)
  V=[Q(0)]*d;V[k]=Q(1)
  for i,q in enumerate(I):V[q]=-X[i,k]
  c=V[:len(A)];f=V[len(A):]
  if not any(f):continue
  U=CC.from_dict(dict(zip(A,c)));W=CC.from_dict(dict(zip(B,f)))
  v=F(U,W)
  if all(v.b(*pts[i]) and v.a(*pts[i])==v.b(*pts[i])*q for i,q in Z):
   degree[len(A),len(B)]+=1;cache[key]=v;return v
 fail.append((j,z,n));return F(0)
W=[]
st=monotonic()
for j,h in enumerate(tags):
 out=[fit(j,0),z,z,z]
 if h:out[h]=fit(j,1)
 W.append(R(out))
 if j%48==0:print(j,'failed',len(fail),'seconds',monotonic()-st,flush=True)
print('fit',degree,'failed',len(fail),'first failures',fail[:12],flush=True)
if fail:sys.exit(1)
# Same independent target/Tucker verifier, now with both middle variables.
P=p/'verify_F497_middle_line_symbolic.py'
rr=P.read_text().split('B=G[\'atoms\'](W)')[1]
rr="B=G['atoms'](W)"+rr
rr=rr.replace("x=F(-1); y=F(v)if a==1 else F(-1)","x=F(u)if a==1 else F(-1); y=F(v)if a==1 else F(-1)")
rr=rr.replace('verify_F497_middle_line_symbolic.json','verify_F499_middle_surface_symbolic.json')
rr=rr.replace("sha256(raw).hexdigest()","sha256(''.join(f.read_text()for f in paths).encode()).hexdigest()")
rr=rr.replace('stats.items()','degree.items()')
rr=rr.replace("middle_x=-1,radical_squares=['(1-y)/2','y*(y-1)/2']","radical_squares=['(-x)*(1-x)*(1-y)/4','(-y)*(1-x)*(1-y)/4']")
exec(compile(rr,str(P),'exec'),globals())
