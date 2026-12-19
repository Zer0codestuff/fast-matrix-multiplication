"""Small exact circuits in the rank-one term spaces of the Smirnov seed."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as F
import json,subprocess
from flint import fmpq_mat
from E80_smirnov_336_exact_flip import native
p=Path(__file__).resolve().parent
def run():
 Q,T,_=native(22);J=[]
 for k in (0,1,2):
    A=[x[k+1]for x in T];L=len(A[0])
    S=str(L)+' '+str(len(A))+'\n'+'\n'.join(' '.join(map(str,x))for x in A)+'\n'
    U=subprocess.run([str(p/'E83_smirnov_336_short_circuits.run')],input=S,text=True,stdout=subprocess.PIPE,check=True)
    W=[]
    for z in U.stdout.splitlines():
      ids=list(map(int,z.split()));o=fmpq_mat([list(A[j])for j in ids])
      if o.rank()==len(ids)-1:W.append(ids)
    print(k,'exact circuits',len(W),'first',W[:6],flush=True);J.append(W)
 R=[];seen=set()
 for a,b in product(J[1],J[2]):
    u=tuple(sorted(set(a)|set(b)))
    if u in seen:continue
    seen.add(u)
    V=[fmpq_mat([list(T[j][k+1])for j in u]).rank()for k in range(3)]
    if max(V)<len(u):R.append(dict(ids=u,span=V))
 R.sort(key=lambda t:(len(t['ids']),t['ids']))
 D=dict(circuits=J,all_mode_deficient_subsets=R);(p/'E83-smirnov-336-exact-short-circuits.json').write_text(json.dumps(D,indent=2)+'\n')
 print('all-mode',len(R),R[:10],flush=True)
if __name__=='__main__':run()
