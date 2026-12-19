from pathlib import Path
import itertools,json,hashlib
base=Path('../../../.local/ref/FastMatrixMultiplication')
paths=sorted(base.glob('schemes/**/2x4x5*m33*.json'))
def bits(v):return sum((int(x)&1)<<i for i,x in enumerate(v))
shapes=[(2,4,5),(4,2,5)]
target={(i*4+j,j*5+k,k*2+i) for i in range(2) for j in range(4) for k in range(5)}
def tr(x,m,n):return [x[i*n+j] for j in range(n) for i in range(m)]
seen={}
log=[]
for p in paths:
 d=json.loads(p.read_bytes())
 try:F=[d[k] for k in 'uvw']
 except KeyError:continue
 if [len(f) for f in F]!=[33]*3 or [len(f[0]) for f in F]!=[8,20,10]:continue
 # Project JSON may use row-major product C rather than row-major trace C; verify all coefficients before accepting.
 found=[]
 for w in (F[2],[tr(v,2,5) for v in F[2]]):
  f=(F[0],F[1],w)
  T=list(zip(*f))
  if all((sum((a[i]&b[j]&c[k]&1) for a,b,c in T)&1)==((i,j,k) in target) for i,j,k in itertools.product(range(8),range(20),range(10))):
   found.append(T)
 assert len(found)==1,p
 T=found[0]
 key=tuple(sorted(tuple(map(bits,t)) for t in T))
 log.append({'file':str(p),'input_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'active':sum(all(map(bits,t)) for t in T),'same_as':seen[key][0] if key in seen else None})
 assert all(all(map(bits,t)) for t in T)
 seen.setdefault(key,(str(p),T))
S=[(p,[(tr(a,2,4),tr(c,5,2),tr(b,4,5)) for a,b,c in T]) for p,T in seen.values()]
with open('binary425-D108-input-pool.txt','w') as f:
 print(len(S),file=f)
 for p,T in S:
  print('4 2 5 33',file=f)
  for axis in zip(*T):
   for v in axis:print(*[int(x)&1 for x in v],file=f)
Path('binary425-D108-input-bits.json').write_text(json.dumps({'shape':[4,2,5],'pool':[{'file':p,'terms':[tuple(map(bits,t)) for t in T]} for p,T in S],'log':log},indent=2)+'\n')
print(log, 'independent bit-triple seeds',len(S))
