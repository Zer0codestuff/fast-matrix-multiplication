import itertools,random,json
random.seed(9)
gtests=ptests=0
for n in range(1,5):
 for z in range(25):
  E=[(i,j,random.choice((-1,1)))for i in range(n)for j in range(n)if random.randrange(3)]
  l=len(E)
  for s in itertools.product((-1,1),repeat=2*n):
   correct=sum(s[i]*s[n+j]==c for i,j,c in E)
   val=sum(c*s[i]*s[n+j]for i,j,c in E)
   assert val==2*correct-l and (4*correct>=3*l)==(2*val>=l)
   gtests+=1
for z in range(5000):
 counts=[(random.randrange(100),random.randrange(100))for _ in range(random.randrange(1,30))]
 counts=[(a,min(a,b))for a,b in counts]
 bad=sum(a for a,b in counts if 4*b<a*3)
 errors=sum(a-b for a,b in counts)
 assert bad<=4*errors
 ptests+=1
print(json.dumps({"literal_graph_bilinear_and_threshold":gtests,"bad_partition_mass":ptests},sort_keys=True))
