"""Linear hash of 1113 proven parity relations, with exact finite XOR decoding."""
import subprocess,json,sys
from pathlib import Path
from random import Random
def main():
  src,out=map(Path,sys.argv[1:]);Q=json.loads(src.read_bytes());P=Q['certificates'];P=sorted(P,key=lambda x:len(x['even_support']))
  best=0;R=[]
  for seed in [55019]:
    rng=Random(seed);forced=12;idx=[i for i in range(len(P)) if P[i]['parity']][:forced]
    k0={j:i for i,j in enumerate(idx)}
    V={};s=0
    for i,Eq in enumerate(P):
       b=(1<<k0[i]) if i in k0 else rng.getrandbits(64-forced)<<forced
       if Eq['parity']:s^=b
       for j in Eq['even_support']:V[j]=V.get(j,0)^b
    H={v:i for i,v in V.items() if v}
    txt=f'{len(H)} {s}\n'+' '.join(map(str,H))+'\n'
    A=subprocess.run(['./tmp/a136_decode','7','45000','650000000'],input=txt,text=True,capture_output=True,check=True)
    U=A.stdout.splitlines();lower=int(U[-1].split()[1]);best=max(best,lower)
    R.append(dict(seed=seed,actual_small_equation_bits=idx,nonzero_syndrome_columns=len(H),stdout=U))
    print(seed,len(H),U,flush=True)
  with out.open('x') as q:json.dump(dict(source_ast=src.name,verified_relaxed_lower_bound=best,checks=R,
    scope='Any true correction must satisfy this linear 64-bit projection of all source parity certificates. No solution in the projection is a rigorous lower bound for the full system.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
