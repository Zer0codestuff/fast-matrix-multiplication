"""Reproducible balanced adaptive scan with exact rational outer gauges."""
from pathlib import Path
from itertools import permutations
from time import perf_counter
import sys,json,subprocess
from E45_adaptive_outer_scan import p
def run(N):
 t0=perf_counter();F=json.load(open(p/'E48-exact-outer-rational-gauge-masks.json'));M=[]
 for V in F:
    a=V['source'];Q=a['shape'];S=V['flags'];r=a['rank']
    for P in permutations(range(3)):
        K=[Q[x] for x in P]
        M.append((V['source_id'],P,K,S,r))
 footer=[]
 for k,(i,P,K,S,r) in enumerate(M):
    footer.append(' '.join(map(str,(*K,r,k))))
    for a in P:
      for V in S[a]:footer.append(str(len(V))+' '+' '.join(str(s)+' '+str(i) for i,(s,_) in enumerate(V)))
 footer='\n'.join(footer)+'\n'
 for name in ('expanded_astra','prior_project_plus_full_odd'):
    table=(p/f'E48-rank-table-{name}-adaptive-cap{N}.txt')
    runs=table.read_text();txt=f'{N} {len(M)}\n'+runs+footer
    with open(p/f'E48-gauged-outer-{name}-cap{N}.log','w') as err:
        r=subprocess.run([str(p/'E48_gauged_outer.run')],input=txt,text=True,stdout=subprocess.PIPE,stderr=err,check=True)
    W=[]
    for a,b,c,b0,n,j,A0,B0,C0,*K in json.loads(r.stdout):
        i,P,D0,S,r=M[j];q=[a//D0[0],b//D0[1],c//D0[2]];m=[a%D0[0],b%D0[1],c%D0[2]]
        W.append(dict(shape=[a,b,c],prior=b0,gauged=n,savings=b0-n,source_id=i,permutation=P,outer_shape=D0,small_widths=q,large_counts=m,flags=[A0,B0,C0],leaf_profile=K))
    W.sort(key=lambda q:(-q['savings'],q['shape']))
    out=dict(cap=N,verified_outer_sources=len(F),orientations=len(M),direct=len(W),winners=W,elapsed=perf_counter()-t0)
    (p/f'E48-gauged-outer-{name}-cap{N}.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:v if k!='winners' else v[:12] for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
