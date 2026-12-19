"""Measure recursive propagation of reusable exact mask-projected outer bounds (cap96)."""
from pathlib import Path
import json,time,subprocess
from regroup_E35_band_matched import HERE
D=HERE.parent/'astra-D';N=96
def close(A):
    rows=''.join(f'{a} {b} {c} {x} 1\n'for (a,b,c),x in A.items())
    T=json.loads(subprocess.check_output([D/'audit_E_close.run',str(N),'pad','allranks'],input=rows,text=True))
    assert len(T)==len(A)
    return {tuple(u[:3]):u[3]for u in T}
def run():
    t0=time.monotonic();P=HERE/'B-E35-ONE-DEFECT-WIDE-PRIOR-cap96.txt'
    K=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
    D0=dict(zip(K,map(int,P.read_text().split()),strict=True));stagespec=[
     ('B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96-wider.json','new','E35 one-defect double cohorts'),
     ('B-E35-NESTED-BAND-OUTER-FRONTIER-cap96.json','new','E35 nested B bands'),
     ('B-E51-TWO-COHORT-OUTER-FRONTIER-cap96.json','new','E51 row-sheared double cohorts')]
    added=0
    for f,rank,tag in stagespec:
        for W in json.loads((HERE/f).read_text())['results']:
            k=tuple(W['sorted_shape']);r=W.get('wider_prior',W['old'])
            if r<D0[k]:D0[k]=r;added+=1
    D0=close(D0);
    (HERE/'B-MASK-PROJECTION-MATCHED-PRIOR-cap96.txt').write_text(' '.join(str(D0[k])for k in K)+'\n')
    A=dict(D0);D1=None;states=[]
    for f,rank,tag in stagespec:
        V=json.loads((HERE/f).read_text())['results'];direct=0
        for W in V:
            k=tuple(W['sorted_shape']);r=W[rank]
            if r<A[k]:A[k]=r;direct+=1
        C=close(A);assert all(C[K]<=A[K]for K in C)
        P0=D0 if D1 is None else D1
        changed=[(k,P0[k],v,P0[k]-v)for k,v in C.items()if v<P0[k]]
        changed.sort(key=lambda t:(-t[-1],t[0]))
        states.append(dict(stage=tag,source=f,direct=direct,after_exact_ordinary_close=len(changed),sum_savings=sum(t[-1]for t in changed),top=changed[:12]))
        A=C.copy();D1=C;print(states[-1],flush=True)
    total=[(k,D0[k],v,D0[k]-v)for k,v in D1.items()if v<D0[k]];total.sort(key=lambda t:(-t[-1],t[0]))
    J=dict(cap=N,scope='matched prior includes each direct seed same-stencil weaker-mask comparator before fixedpoint, plus F05/D/F08/F14/F42/F44/F46 and grouped shears; monotone ordinary sum, padding and Kronecker',matching_older_seed_updates=added,direct_shape_count=len({k for f in states for k in [tuple(w['sorted_shape'])for w in json.loads((HERE/f['source']).read_text())['results']]}),changed=len(total),sum_improvement=sum(t[-1]for t in total),stages=states,biggest=total[:40],seconds=time.monotonic()-t0)
    (HERE/'B-MASK-PROJECTION-FIXEDPOINT-cap96.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('stages','biggest')else v[:3]for k,v in J.items()},flush=True)
if __name__=='__main__':run()
