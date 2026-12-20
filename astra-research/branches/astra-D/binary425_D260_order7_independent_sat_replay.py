"""Independent compact basis orbit coverage, dual coefficients, and SAT sample."""
import itertools as I, json, z3, time
from functools import reduce
from pathlib import Path
from collections import Counter
out=[]
for p in sorted(Path('.').glob('binary425-D257-order7-case*-basis*.xcnf')):
 k=p.stem;S=p.read_text().splitlines();_,_,n,c=S[0].split();n,c=int(n),int(c);assert c==len(S)-1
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
Path('binary425-D260-order7-independent-sat-replay.json').write_text(json.dumps(out,indent=2)+'\n')
