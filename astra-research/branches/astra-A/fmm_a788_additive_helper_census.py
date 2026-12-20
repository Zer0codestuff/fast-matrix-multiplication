"""One/two-helper scope via independent modal substitution and split deletion."""
import argparse,collections,itertools,json,random
p=argparse.ArgumentParser();p.add_argument('--trials3',type=int,default=30000);p.add_argument('--trials4',type=int,default=10000);a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A787-unrestricted-active-14-rank.json'))['component']
def bt(V):return sum(1<<j for j,x in enumerate(V)if x%2)
def R(x,B):
 for k,v in sorted(B.items(),reverse=True):
  if x>>k&1:x^=v
 return x
def basis(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i in B:v^=B[i]
   else:B[i]=v;break
 return B
A=[list(map(bt,O[k]))for k in 'uvw'];B=[basis(A[k][j]for j in I)for k in range(3)]
C=[[R(x,b)for x in row]for row,b in zip(A,B)]
Q=[j for j in range(313)if j not in I]
G=collections.defaultdict(list)
for j in Q:G[tuple(int(C[k][j]!=0)for k in range(3))].append(j)
dist={}
def witness(S):
 h=len(S)
 for k in range(3):
  b,c=[x for x in range(3)if x!=k]
  if len(basis(C[k][j]for j in S))!=h:continue
  # The hole quotient in k kills h actual paid terms. On b and c pick
  # annihilating projections separately; preserve original modal spaces.
  for mask in range(1<<h):
   U=[j for i,j in enumerate(S)if mask>>i&1]
   V=[j for i,j in enumerate(S)if not mask>>i&1]
   if len(basis(A[b][j]for j in U))!=len(basis(C[b][j]for j in U)):continue
   if len(basis(A[c][j]for j in V))!=len(basis(C[c][j]for j in V)):continue
   return k,mask
 return None
def check(J):
 stats=collections.Counter();fail=[];cert=[]
 for S in J:
  W=witness(S)
  if W is None:fail.append(S)
  else:stats[W[0],W[1]]+=1;cert.append([*S,*W])
 return dict(pass_count=len(cert),fail_count=len(fail),fail=fail,cert=cert,case_stats=[[*k,v]for k,v in sorted(stats.items())])
D={}
for h in range(1,5):
 rng=random.Random(137912+h)
 if h<=2:J=itertools.combinations(Q,h)
 else:J=sorted(set(tuple(sorted(rng.sample(Q,h)))for j in range([a.trials3,a.trials4][h-3])))
 D[h]=check(J);D[h]['complete_scope']=(h<=2)
 R0=D[h];print(h,'pass',R0['pass_count'],'unresolved',R0['fail_count'],R0['fail'][:25],flush=True)
with open('FMM-A788-additive-helper-census.json','x')as f:
 json.dump(dict(component=I,dimensions=list(map(len,B)),helper_patterns=[[*k,v]for k,v in sorted(G.items())],
    cardinality=D),f,separators=(',',':'));f.write('\n')
