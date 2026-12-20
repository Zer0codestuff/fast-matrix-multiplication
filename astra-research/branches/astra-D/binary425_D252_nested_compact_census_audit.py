"""Independent compact basis orbit coverage, dual coefficients, and SAT sample."""
import itertools as I, json, z3, time
from functools import reduce
from pathlib import Path
from collections import Counter
D=json.loads(Path('binary425-D249-nested-compact-bases.json').read_text())
def dy(a,b):return (b if a&1 else 0)^((b if a&2 else 0)<<3)
def span(L):
 S={0}
 for x in L:S|={y^x for y in S}
 return S
def bits(x):return [i for i in range(8)if x>>i&1]
def app(M,v):
 z=0
 for i in bits(v):z^=M[i]
 return z
L=[(i,j)for i,j in I.permutations((1,2,3),2)]
G=[(1,u,v)for u,v in I.permutations(range(2,8),2)if len(span([1,u,v]))==8]
key=lambda S:tuple(sorted(S))
B=set()
for k,C in enumerate(D['classes']):
 T=C['factors'];S=key((a,w)for a,b,w in T);Y=set()
 for M,N in I.product(L,G):Y.add(key((app(M,a),app(N,w))for a,w in S))
 assert len(Y)==C['orbit_size'] and min(Y)==S and not (Y&B)
 B|=Y
 for j in range(6):
   e=0
   for a,b,w in T:
    if b>>j&1:e^=dy(a,w)
   assert e==1<<j
   assert len(span(dy(a,w)for a,w in S))==64
Z={(tuple(C))for C in I.combinations(list(I.product(range(1,4),range(1,8))),6)if len(span(dy(a,b)for a,b in C))==64}
assert B==Z and len(Z)==21000
print('Distinct complete bases',len(Z),'orbits',len(D['classes']),flush=True)
f0='binary425-D249-nested-compact-basis'
out=[]
for k in [0,1,7,10,12,16,30,51,53,75,84,108,151,164,165]:
 p=Path(f'{f0}-{k:03}.xcnf');S=p.read_text().splitlines();_,_,n,c=S[0].split();n,c=int(n),int(c);assert c==len(S)-1
 V=[None]+[z3.Bool('v'+str(j))for j in range(1,n+1)]
 f=lambda i: V[i] if i>0 else z3.Not(V[-i])
 Q=z3.SolverFor('QF_FD');Q.set(timeout=7000)
 for l in S[1:]:
  x=l.startswith('x');a=list(map(int,(l[1:]if x else l).split()))
  z=[f(i)for i in a[:-1]];assert a[-1]==0
  Q.add(reduce(z3.Xor,z)if x else z3.Or(z))
 t=time.time();res=Q.check()
 print(k,str(res),round(time.time()-t,3),flush=True)
 assert res!=z3.sat
 out.append([k,str(res)])
Path('binary425-D252-nested-compact-basis-audit.json').write_text(json.dumps(dict(bases=len(Z),orbits=len(D['classes']),sample=out),indent=2)+'\n')
