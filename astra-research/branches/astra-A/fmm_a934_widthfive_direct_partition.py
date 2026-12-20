"""Find proper helper blocks splitting off from core+fewer helpers."""
import argparse,collections,itertools,json
from pathlib import Path
import flint
exec(Path('fmm_a851_rational_helper_additivity.py').read_text().split('out={}')[0])
F=json.load(open('FMM-A930-rational-widthfive-exact-batch.json'))
H=sorted(F['open']+F['batch'],key=lambda t:t['helpers'])
C0=collections.Counter();out=[]
for d in H:
    J=d['helpers'];R=d['quotient_ranks']
    c=None
    for m in range(1,len(J)+1):
        for B0 in itertools.combinations(J,m):
            L=[j for j in J if j not in B0]
            Q=[rank0(C[k][i]for i in L)for k in range(3)]
            M=[rank0(A[k][i]for i in B0)for k in range(3)]
            if all(x+y==z for x,y,z in zip(Q,M,R)):
                # Replay against physical (non-quotient) matrices independently.
                S=[flint.fmpz_mat([A[k][i]for i in I+L]).rank() for k in range(3)]
                S1=[flint.fmpz_mat([A[k][i]for i in I+J]).rank() for k in range(3)]
                assert all(x+y==z for x,y,z in zip(S,M,S1))
                c=dict(detached=B0,remaining=L,detached_modal=M,retained_modal=S,full_modal=S1)
                break
        if c:break
    C0[len(c['detached'])if c else 0]+=1
    out.append(dict(helpers=J,certificate=c))
print(dict(sorted(C0.items())),flush=True)
f=Path('FMM-A934-widthfive-direct-partition.json')
with f.open('x')as file:json.dump(out,file,indent=2);file.write('\n')
