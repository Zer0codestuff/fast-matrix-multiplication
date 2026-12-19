"""Finite literature-derived border recipes, separated from exact catalog values."""
import itertools,re,json,time,collections,math
from pathlib import Path
from fractions import Fraction

ROOT=Path('../../../.local/ref/lille.html');APA=Path('tmp/apa')
TARGET=(7,7,9);N=10
def key(S):return tuple(sorted(S))
def tok(z):
 z=z.strip('()')
 S=[]
 for v in z.split('+'):
  m=re.fullmatch(r'(-?)([0-9]*(?:/[0-9]+)?)(x(?:[0-9]+)?(?:i)?|)',v)
  assert m,(z,v)
  a,b,x=m.groups();c=Fraction(b or '1')*(-1 if a else 1)
  if not c:continue
  if not x:p=0
  else:p=int(x[1:].rstrip('i')or '1')*(-1 if x.endswith('i')else 1)
  S.append((p,c))
 return S
def read(P):
 s=P.name
 m=re.search(r'(\d)(\d)(\d)',s);d=tuple(map(int,m.groups()))if m else(2,2,2)
 W=[[]]
 for l in P.read_text().splitlines():
  if l.startswith('#'):
   if W[-1]:W.append([])
   continue
  if l.strip():W[-1].append([tok(x)for x in l.split()])
 if not W[-1]:W.pop()
 assert len(W)==3;u,v,w=d
 assert list(map(len,W))==[u*v,v*w,w*u]
 F=list(zip(*(list(zip(*U))for U in W)))
 assert len(F)==len(W[0][0])
 # A/B/C row order can be row-major or column-major; identify it by exact coefficient replay.
 for style in itertools.product((0,1),repeat=3):
  axes=[(u,v),(v,w),(u,w)]
  INV=[]
  for (a,b),m in zip(axes,style):
   INV.append(list(range(a*b))if m==0 else [i+j*a for i in range(a)for j in range(b)])
  T=[tuple(tuple(z[j]for j in P)for z,P in zip(U,INV))for U in F]
  CO=collections.defaultdict(collections.Counter)
  for A in T:
   for ((i,x),(j,y),(k,z))in itertools.product(*[[(j,t)for j,t in enumerate(U)if t]for U in A]):
    for (a,p),(b,q),(c,r)in itertools.product(x,y,z):CO[a+b+c][i,j,k]+=p*q*r
  E={a:{b:c for b,c in Q.items()if c}for a,Q in CO.items()if any(Q.values())}
  mi=min(E);Z=E[mi];truth={(v*i+k,w*k+j,w*i+j)for i,k,j in itertools.product(range(u),range(v),range(w))}
  if set(Z)==truth and len(set(Z.values()))==1:
   return dict(name=s,shape=d,rank=len(T),terms=T,border=(len(E)>1),style=style,shift=mi)
 raise ValueError(s)
F=[]
for p in sorted(APA.iterdir()):
 try:x=read(p)
 except (AssertionError,ValueError) as e:
  print('SKIP',p,e,flush=True);continue
 F.append(x)
 print('VERIFIED_LEAF',x['name'],x['shape'],x['rank'],x['border'],x['style'],x['shift'],flush=True)
# Exact leaves from Lille are separate from approximate leaves; no exact rank for the target is used as the border comparison.
E={}
for l in ROOT.read_text().splitlines():
 m=re.search(r'<tr id="(\d+)x(\d+)x(\d+)".*?&lang;\d+&times;\d+&times;\d+:(\d+)&rang;',l)
 if not m:continue
 a,b,c,r=map(int,m.groups())
 if c<=N and (a,b,c)!=TARGET:E[(a,b,c)]=r
for a in range(1,N+1):
 for b in range(a,N+1):E[1,a,b]=a*b
E[TARGET]=441
D={}
def node(c,rule,*P):return(c,rule,*P)
def put(X,k,V):
 if k not in X or X[k][0]>V[0]:X[k]=V;return True
 return False
for x in F:
 if x['border']:put(D,key(x['shape']),node(x['rank'],'explicit approximate',x['name']))
# Primary papers for numerical bounds whose full coefficients are not required for this finite comparison.
P0='https://www.mathnet.ru/php/archive.phtml?jrnid=zvmmf&option_lang=eng&paperid=9955&wshow=paper'
for a,b,c,r in [(2,2,2,7),(2,2,3,10),(2,2,4,13),(2,3,3,14),(2,2,5,16),(2,3,4,19),(2,2,6,20),(3,3,3,20),(2,2,7,23),(2,3,5,23),(2,4,4,24),(2,2,8,26),(3,3,4,27),(2,3,6,28),(2,2,9,29),(2,4,5,32),(2,2,10,32),(2,3,7,33),(3,3,5,34),(3,4,4,35),(2,3,8,37),(2,4,6,37),(2,5,5,38),(3,3,6,39),(2,3,9,42),(2,4,7,43),(3,4,5,46),(4,4,4,46),(2,3,10,47),(3,3,7,47),(2,4,8,48)]:
 put(D,(a,b,c),node(r,'Smirnov Table 1',P0))
put(D,(5,5,5),node(89,'Sedoglavic-Smirnov 2021','https://arxiv.org/abs/2101.12568'))
K=sorted(itertools.combinations_with_replacement(range(1,N+1),3),key=lambda q:(sum(q),q))
for a in K:
 E.setdefault(a,math.prod(a))
T0={k:node(v,'Lille exact comparator'if k!=TARGET else 'naive exact comparator',k)for k,v in E.items()}
def best(q):
 return min([T0[q],D.get(q,(10**9,))],key=lambda n:n[0])
def show(q):
 return D.get(q,(None,))[0]
def close():
 for step in range(5):
  n=0
  for y in K:
   for j,v in enumerate(y):
    for k in range(1,v):
     a=list(y);a[j]=k;a=key(a);b=list(y);b[j]=v-k;b=key(b)
     if a in D:n+=put(D,y,node(D[a][0]+best(b)[0],'split',j,k,D[a],best(b)))
     if b in D:n+=put(D,y,node(best(a)[0]+D[b][0],'split',j,k,best(a),D[b]))
   # exact/tabled border block tensor product; permit crop from a larger product.
   for a in ((2,2,2),(2,2,3),(2,2,4),(2,3,3),(3,3,3),(3,3,4),(4,4,4),(5,5,5)):
    B=key(a);v=best(B)
    for aa in set(itertools.permutations(a)):
     z=key(tuple((d+c-1)//c for d,c in zip(y,aa)))
     V=best(z)
     if B in D:n+=put(D,y,node(D[B][0]*V[0],'tensor product then crop',aa,z,D[B],V))
     if z in D:n+=put(D,y,node(v[0]*D[z][0],'tensor product then crop',aa,z,v,D[z]))
  for y in reversed(K):
   for j in range(3):
    if y[j]>=N:continue
    z=list(y);z[j]+=1;z=key(z)
    if z in D:n+=put(D,y,node(D[z][0],'crop',z,D[z]))
  print('RECIPES',step,n,show(TARGET),show((6,6,9)),flush=True)
  if not n:break
close()
def parts(d,n):
 for z in itertools.combinations(range(1,d),n-1):
  u=(0,*z,d);yield tuple(v-u for u,v in zip(u,u[1:]))
def shape_masks(T):
 a,b,c=T['shape'];F=[]
 for s in T['terms']:
  P=[]
  for l,r,k in [(0,a,b),(1,b,c),(2,a,c)]:
   u=v=0
   for i,x in enumerate(s[l]):
    if x:u|=1<<(i//k);v|=1<<(i%k)
   P.extend((u,v))
  F.append(P)
 return F
def attempt(y,T):
 a,b,c=T['shape'];B=shape_masks(T);least=10**9;ans=None
 for Y in set(itertools.permutations(y)):
  for x,t,z in itertools.product(parts(Y[0],a),parts(Y[1],b),parts(Y[2],c)):
   def dims(v):
    return [max((a for j,a in enumerate(v)if h>>j&1),default=0)for h in range(1<<len(v))]
   X,Y0,Z=map(dims,(x,t,z));N=[]
   for al,ar,bl,br,gl,gr in B:
    w=key((min(X[al],X[gl]),min(Y0[ar],Y0[bl]),min(Z[br],Z[gr])))
    N.append(w)
   L0=[best(w)for w in N];p=sum(v[0]for v in L0)
   if not T['border'] and all(w not in D or r is T0[w]for w,r in zip(N,L0)):
    q=[(D[w][0]-r[0],i)for i,(w,r) in enumerate(zip(N,L0))if w in D]
    if not q:continue
    z0,j=min(q);p+=z0;L0[j]=D[N[j]]
   if p<least:least=p;ans=node(p,'explicit uneven padded outer template',T['name'],Y,[x,t,z],N,L0)
 return ans
subset=[(5,5,6),(5,6,6),(6,6,7),(6,6,9),(6,7,9),(7,7,7),(7,7,8),(5,7,9),TARGET]
T1=[x for x in F if max(x['shape'])<=3]
for k in subset:
 for T in T1:
  w=attempt(k,T)
  if w:put(D,k,w)
 print('OUTER',k,show(k),flush=True)
close()
print('BEST COMPETITOR',show(TARGET),D.get(TARGET))
with open('FMM-A683-779-border-literature-competitor-dp.json','x')as f:json.dump(dict(target=TARGET,best_border_derived=D[TARGET],known_explicit_leaves=[{k:v for k,v in T.items()if k!='terms'}for T in F],exact_target_excluded=True,lille_snapshot_sha=__import__('hashlib').sha256(ROOT.read_bytes()).hexdigest()),f,indent=2);f.write('\n')
