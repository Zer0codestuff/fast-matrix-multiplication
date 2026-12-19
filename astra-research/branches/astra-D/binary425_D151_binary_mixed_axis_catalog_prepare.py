"""Read and fully check public nearby binary/2-integral rectangular MM decompositions."""
from pathlib import Path
import itertools,json,re
from fractions import Fraction as Q
D=Path('../../../.local/ref/renew/solven.json')
X=json.loads(D.read_bytes())['schemes']
Z=(2,4,5)
def linear(text,pat,width,idx):
    text=text.replace(' ','')
    if not text.startswith(('+','-')):text='+'+text
    Z=[Q(0)]*width
    for term in re.findall(r'[+-][^+-]+',text):
      x=re.fullmatch(r'([+-])(?:(\d+(?:/\d+)?)\*?)?('+pat+')',term)
      assert x,(text,term)
      q=Q(x[2]or'1')*(-1 if x[1]=='-'else 1)
      Z[idx(x[3])]+=q
    return Z
def solve_source(s,d):
 a,b,c=d;R=s['rank'];T=[]
 for k,m in enumerate(s['multiplications'],1):
    m=re.fullmatch(r'm(\d+)\s*=\s*\(([^()]*)\)\s*\*\s*\(([^()]*)\)',m)
    assert m and int(m[1])==k
    A=linear(m[2],rf'a[1-{a}][1-{b}]',a*b,lambda z:b*(int(z[1])-1)+int(z[2])-1)
    B=linear(m[3],rf'b[1-{b}][1-{c}]',b*c,lambda z:c*(int(z[1])-1)+int(z[2])-1)
    T.append((A,B,[Q(0)]*(a*c)))
 assert len(T)==R
 for z in s['elements']:
    m=re.fullmatch(rf'c([1-{a}])([1-{c}])\s*=\s*(.*)',z)
    assert m,z
    w=linear(m[3],r'm[1-9][0-9]*',R,lambda z:int(z[1:])-1)
    for k,q in enumerate(w):T[k][2][a*(int(m[2])-1)+int(m[1])-1]=q
 assert all(x.denominator%2 for t in T for v in t for x in v)
 H=[[sum((x.numerator&1)<<j for j,x in enumerate(v))for v in t]for t in T]
 C=[x for x in H if all(x)]
 L=set((i*b+j,j*c+k,k*a+i)for i in range(a)for j in range(b)for k in range(c))
 for U,V,W in C:
  L.symmetric_difference_update((i,j,k)for i,j,k in itertools.product(range(a*b),range(b*c),range(a*c))if (U>>i)&(V>>j)&(W>>k)&1)
 assert not L
 return C

def trot(T,d,p):
 a,b,c=d
 if p in ((0,1,2),(1,2,0),(2,0,1)):
  l=p[0];return [tuple(t[(i+l)%3]for i in range(3))for t in T]
 # Reverse orientation, then cyclically rotate.
 def trans(x,a,b):return sum(((x>>(i*b+j))&1)<<(j*a+i)for i in range(a)for j in range(b))
 A=[[trans(U,a,b),trans(W,c,a),trans(V,b,c)]for U,V,W in T]
 old=(1,0,2);idx=old.index(p[0]);assert tuple(old[(idx+i)%3]for i in range(3))==p
 return [tuple(t[(idx+i)%3]for i in range(3))for t in A]

pool=[];bad=[];seen=set()
for s in X:
 m=re.search(r'(\d)x(\d)x(\d)-r(\d+)-',s['file'])
 if not m or not s.get('multiplications')or not s.get('elements')or 'F2'not in s['fields']:continue
 d=tuple(map(int,m.groups()[:3]));r=s['rank']
 for p in itertools.permutations(range(3)):
  w=tuple(d[i]for i in p)
  if any(k>j for j,k in zip(w,Z))or sum(j>k for j,k in zip(w,Z))!=2 or sorted(j-k for j,k in zip(w,Z))!=[0,1,2]:continue
  if max(w)>8 or sum(w)-sum(Z)>3 or r>64:continue
  try:T=solve_source(s,d)
  except (AssertionError,ValueError,TypeError)as e:bad.append([s['file'],str(e)]);continue
  T=trot(T,d,p);K=(w,tuple(sorted(T)))
  if K in seen:continue
  seen.add(K)
  pool.append({'shape':w,'rank':len(T),'source':s['file'],'terms':T})
pool.sort(key=lambda t:(sum(t['shape']),t['shape'],t['rank']))
Path('binary425-D151-one-plus-two-catalog-verified.json').write_text(json.dumps({'sources':pool,'omitted_parser':bad},indent=2)+'\n')
with open('binary425-D151-one-plus-two-catalog-input.txt','w')as f:
 print(len(pool),file=f)
 for item in pool:
  print(*item['shape'],item['rank'],file=f)
  for t in item['terms']:print(*t,file=f)
print('checked',len(pool),'omitted',len(bad))
for k,x in enumerate(pool):print(k,x['shape'],x['rank'],x['source'])
