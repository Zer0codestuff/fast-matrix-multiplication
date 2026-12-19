"""Optimise singly large block flags and imbalance of Strassen inner leaves."""
from pathlib import Path
from itertools import product,permutations
from E45_adaptive_outer_scan import D,base,p
import sys,json,time,subprocess
def run(N,delta):
 now=time.perf_counter();J=json.load(open(p/'E48-exact-outer-rational-gauge-masks.json'));P={}
 for j in J:
    if j['source']['rank']!=7:continue
    for (ia,(a,_)),(ib,(b,_)),(ic,(c,_)) in product(*[list(enumerate(x[1]))for x in j['flags']]):
        z=[0]*8
        for t in range(7):
            m=(1<<t);x=sum(1<<l for l,k in enumerate((a,b,c)) if not (k&m));z[x]+=1
        P.setdefault(tuple(z),(j['source_id'],ia,ib,ic))
 print('patterns',len(P),flush=True)
 for q in ('expanded_astra','prior_project_plus_full_odd'):
    table=(p/f'E48-rank-table-{q}-adaptive-cap{N}.txt')
    runs=table.read_text()
    txt=f'{N} {delta} {len(P)}\n'+runs+'\n'.join(' '.join(map(str,(*j,*i)))for i,j in P.items())+'\n'
    r=subprocess.run([str(p/'E49_strassen_unbalanced.run')],input=txt,text=True,stdout=subprocess.PIPE,check=True)
    W=json.loads(r.stdout);W.sort(key=lambda q:(q[4]-q[3],q[:3]))
    out=dict(cap=N,delta=delta,distinct_leaf_class_profiles=len(P),direct=len(W),winners=W,elapsed=time.perf_counter()-now)
    path=p/f'E49-strassen-unbalanced-{q}-d{delta}-cap{N}.json'
    path.write_text(json.dumps(out,indent=2)+'\n');print({k:v if k!='winners' else v[:12] for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
