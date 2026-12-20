"""One irreducible rank-two slice plus two raw atoms: exact 5→4 constructive scan."""
import json,itertools,collections,argparse,time
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('irreducible_source')
p.add_argument('--seconds',type=int,default=80);p.add_argument('--max-tests',type=int,default=400000);a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=[i for i in range(3)if i!=a.axis]
P0=json.load(open(f'FMM-A735-full-physical-raw-rankone-axis{a.axis}-min1-seed2.json'));assert P0['status']=='unsatisfiable'
N0=json.load(open(a.irreducible_source));assert N0['profile'][1]==a.axis
D=[49,63,63];e=D[t]
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for u in G:x^=u
 return x
T0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')));R=[pair(v[s],v[t])for v in T0]
A=[]
for V in P0['verified_solutions']:
 u,v=mask(V['first']),mask(V['second']);h=mask(V['anchors'])
 assert pair(u,v)==xsum(R[i]for i in bits(h))
 A.append((u,v,h))
G=[]
for S in N0['solutions']:
 c=mask(S['anchor_support']);X=[(mask(u),mask(v))for u,v in zip(S['first'],S['second'])]
 assert xsum(pair(x,y)for x,y in X)==xsum(R[i]for i in bits(c))
 G.append((c,X))
src=__import__('pathlib').Path('fmm_a749_higher_coset_paid_arity.py').read_text()
exec(src[src.index('def solve_maps('):src.index('def keep(')])
index=collections.defaultdict(set)
for i,(u,v,x) in enumerate(A):
 for j in bits(x):index[j].add(i)
def near(x):
 return set().union(*(index[j]for j in bits(x)))
def keep(H,V,C,paid):
 U0=set(H);W=[]
 for i,p in enumerate(T0):
  if i in U0:continue
  p=list(p);p[a.axis]^=xsum(V[j]for j,x in enumerate(C)if x>>i&1)
  if all(p):W.append(p)
 for (u,v),z in zip(paid,[V[0],V[0],V[1],V[2]]):
  if not z:continue
  q=[0]*3;q[s]=u;q[t]=v;q[a.axis]=z;W.append(q)
 truth={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
 S=set()
 for p in W:S.symmetric_difference_update(itertools.product(*[list(bits(i))for i in p]))
 assert S==truth and len(W)<=312
 V=dict(n=O['n'],m=len(W))
 for i,k in enumerate('uvw'):V[k]=[[int(v[i]>>j&1)for j in range(D[i])]for v in W]
 with open(f'FMM-A756-two-external-two-inside-free{a.axis}-F2-exact{len(W)}.json','x')as file:json.dump(V,file,separators=(',',':'));file.write('\n')
 return len(W)
tests=0;found=[];start=time.monotonic();ended=False;hits_by_weight=collections.Counter()
for M,paid in G:
 if time.monotonic()-start>a.seconds:ended=True;break
 Q=near(M)
 for i in Q:
  u,v,x=A[i]
  for j in (Q|near(x))-{i}:
   if j<i and j in Q:continue
   w,z,y=A[j];C=[M,x,y]
   tests+=1
   for H,V in matches(C):
    R0=keep(H,V,C,paid+[(u,v),(w,z)]);found.append(dict(removed=H,rank=R0,raw_supports=[list(bits(c))for c in C]));print('FOUND',a.axis,H,R0,flush=True);break
   if found or tests>=a.max_tests:ended=True;break
  if ended:break
 if ended:break
print(a.axis,'irreducible seeds',len(G),'tested connected mixtures',tests,'ended',ended,'found',len(found),flush=True)
with open(f'FMM-A756-two-external-two-inside-free{a.axis}.json','x')as file:json.dump(dict(axis=a.axis,tested=tested if False else tests,ended=ended,findings=found),file,indent=2);file.write('\n')
