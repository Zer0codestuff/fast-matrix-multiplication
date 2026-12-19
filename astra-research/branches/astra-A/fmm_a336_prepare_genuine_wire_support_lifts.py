"""Prioritize verified binary mixed-fiber seeds for exact ternary sign-lift, preserving literal W."""
from pathlib import Path
from itertools import product
import argparse,json,collections,numpy as np
from scipy.optimize import linear_sum_assignment
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('binary',type=Path);p.add_argument('out',type=Path);p.add_argument('--keep',type=int,default=10);a=p.parse_args();T=json.loads(a.source.read_bytes());X=json.loads(a.binary.read_bytes());B=[tuple(bits(w) for w in v)for v in zip(*(T[k]for k in 'uvw'))];R=T['m'];O=collections.defaultdict(list);D=[len(T[k][0])for k in 'uvw'];
 for i,v in enumerate(B):O[v[2]].append(i)
 rows=[];seen=set()
 for i,c in enumerate(X['genuine']):
    S=tuple(sorted(map(tuple,c['scheme'])));assert len(S)==R;
    if S in seen:continue
    seen.add(S);score=sum(x.bit_count()for u in S for x in u)-R*3
    rows.append((score,i,S,c['slots']))
 keep=[]
 for score,i,S,slots in sorted(rows)[:a.keep]:
    Q=collections.defaultdict(list)
    for t in S:Q[t[2]].append(t)
    assert Q.keys()==O.keys() and all(len(Q[k])==len(O[k])for k in Q)
    N=[None]*R
    for w,uu in Q.items():
        vv=O[w];A=np.array([[(t[0]^B[j][0]).bit_count()+(t[1]^B[j][1]).bit_count()for j in vv]for t in uu]);F,G=linear_sum_assignment(A)
        for f,g in zip(F,G):N[vv[g]]=uu[f]
    L={k:[] for k in 'uvw'}
    for j,u in enumerate(N):
       for i0,k in enumerate('uv'):
          L[k].append([(T[k][j][r] if T[k][j][r] else 1) if u[i0]>>r&1 else 0 for r in range(D[i0])]);
       L['w'].append(T['w'][j][:]);
    out=a.out.with_name(a.out.stem+f'-support-{i:03}.json');out.open('x').write(json.dumps(dict(n=T['n'],m=R,**L),separators=(',',':'))+'\n');keep.append(dict(id=i,path=str(out),slots=slots,naive=score,hamming_products=sum(x!=y for x,y in zip(N,B))))
 print(dict(unique_binary_supports=len(seen),naive_base=sum(x.bit_count()for u in B for x in u)-R*3,selected=keep),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=str(a.source),binary_source=str(a.binary),unique=len(seen),seed_cases=keep,scope='Prioritized binary support candidates only; literal signs changed nowhere in W, other signs arbitrary pending exact lift.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
