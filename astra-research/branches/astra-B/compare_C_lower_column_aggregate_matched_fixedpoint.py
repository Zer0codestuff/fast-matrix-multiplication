"""Strictly matched ordinary closure after C-lower leaf replacement."""
from pathlib import Path
import json,subprocess,time
from scout_E35_joint_rectangular_outer_frontier import rank_table,close,HERE
N=96;P=HERE.parent/'astra-D'/'audit_E_close.run'

def run():
 t0=time.monotonic();R=rank_table();H=json.loads((HERE/'B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-v2-cap96-budget20.json').read_text())
 for k,r,p in H['all_same_stencil_old_updates']:k=tuple(k);R[k]=min(R[k],r)
 for W in H['wins']:k=tuple(W['sorted_shape']);R[k]=min(R[k],W['new'])
 R=close(R);H=json.loads((HERE/'B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-relaxed-cap96-budget12.json').read_text())
 for k,r,p in H['all_same_stencil_old_updates']:k=tuple(k);R[k]=min(R[k],r)
 for W in H['wins']:k=tuple(W['sorted_shape']);R[k]=min(R[k],W['new'])
 R=close(R);J=json.loads((HERE/'B-E35-C-LOWER-COLUMN-AGGREGATE-OUTER-PALETTE-cap96.json').read_text());old=R.copy()
 for k,r,p in J['all_same_stencil_old_updates']:
    k=tuple(k);old[k]=min(old[k],r)
 A=close(old);B=A.copy();sources={}
 for W in J['wins']:
    k=tuple(W['sorted_shape']);r=W['new']
    if r<B[k]:B[k]=r;sources[k]=W
 C=close(B);T=sorted(((k,A[k],v,A[k]-v)for k,v in C.items()if v<A[k]),key=lambda v:(-v[-1],v[0]));assert all(C[K]<=A[K]for K in C)
 I=[(k,A[k],C[k],A[k]-C[k])for k,a,b,g in T if C[k]<B[k]]
 optional=[k for k,*v in T[:3]]+[k for k,*v in I[:6]];K=list(dict.fromkeys(optional))
 rows=''.join(f'{a} {b} {c} {x} {2 if (a,b,c) in sources else 1}\n'for (a,b,c),x in B.items())
 raw=json.loads(subprocess.check_output([P,str(N),'pad',*('x'.join(map(str,k))for k in K)],input=rows,text=True))['rows']
 def proof(t):
    a,b,c,m,*Z=t;k=(a,b,c)
    if not Z:return dict(shape=k,rank=B[k] if m else a*b*c,source_class=m,**({'projected_recipe':sources[k]}if m==2 else {}))
    U=list(map(proof,Z));q=[v['rank']for v in U];r=q[0]if m==-1 else q[0]+q[1]if m==-2 else q[0]*q[1]
    return dict(shape=k,rank=r,operation={-1:'crop',-2:'split',-3:'product'}[m],children=U)
 Q={}
 for k,(r,t) in zip(K,raw,strict=True):
    V=proof(t);assert V['rank']==r==C[k];Q['x'.join(map(str,k))]=V
 O=dict(cap=N,scope='same direct stencil old seeds are included before any closure; comparison to all relaxed one-defect C lower seeds (both former stages) and same-stencil old updates before exact ordinary closure; exact trim/split/tensor closure',old_stencil_seeds=len(J['all_same_stencil_old_updates']),active_direct=len(sources),changed=len(T),indirect=len(I),saved=sum(t[-1]for t in T),top=T[:30],indirect_top=I[:30],provenance=Q,seconds=time.monotonic()-t0)
 (HERE/'B-E35-C-LOWER-COLUMN-AGGREGATE-MATCHED-FIXEDPOINT-cap96.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v if k not in ('top','indirect_top')else v[:6]for k,v in O.items()if k!='provenance'},flush=True)
if __name__=='__main__':run()
