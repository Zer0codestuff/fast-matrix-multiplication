"""Uniform two-column anchor family against identical old compositions/closure."""
from pathlib import Path
import math,json,time
from scout_E35_joint_rectangular_outer_frontier import rank_table,close
HERE=Path(__file__).resolve().parent

def run():
 t0=time.monotonic();L=rank_table();S={}
 for f in ('B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-v2-cap96-budget20.json','B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-relaxed-cap96-budget12.json','B-E35-C-LOWER-COLUMN-AGGREGATE-OUTER-PALETTE-cap96.json'):
    J=json.loads((HERE/f).read_text())
    for k,r,p in J['all_same_stencil_old_updates']:
        k=tuple(k);L[k]=min(L[k],r)
    for P in J['wins']:k=tuple(P['sorted_shape']);L[k]=min(L[k],P['new'])
 for N in json.loads((HERE/'B-E35-C-LOWER-EXACT-LEAF-INVENTORY.json').read_text()):
    k=tuple(sorted(N['shape']));L[k]=min(L[k],N['new'])
 L=close(L)
 R=[]
 for d in range(6,24):
    n=2*d+1;t=(8*d**3+54*d*d+76*d+9)//3;r1=t-2*d*(d+1)-4*d-1;r2=t-4*d*(d+1)-6*d-2
    r3=r2-2*(6*d+3)-4-1
    A=(d+1,2*d,2*d);B=(d+1,2*d-2,n);s=(3*d+2,4*d-2,4*d+1)
    Q=r1+r2+r3+L[A]+2*L[B];old=Q+r1-(4*d-5);new=Q+r1-(4*d-3)
    old0=L[s];S[s]=min(old,old0),min(new,old0)
    R.append(dict(d=d,shape=s,r1=r1,r2=r2,r_E38=r3,plain_leaf=(A,L[A]),duplicate=(B,L[B]),old_same_stencil=old,new_same_stencil=new,prior_closed=old0))
 A=L.copy();B=L.copy()
 for s,(old,new)in S.items():A[s]=old;B[s]=new
 A=close(A);B=close(B);T=sorted(((s,A[s],B[s],A[s]-B[s])for s in A if A[s]>B[s]),key=lambda v:(-v[-1],v[0]))
 I=dict(scope='same uniform Winograd wrapper, old ordinary exterior common-column control, pinned relaxed C-lower portfolio, same crop/split/tensor closure; guaranteed uniform leaf rank not incidental witness improvements',profile=R,direct=sum(a>b for a,b in S.values()),changed=len(T),sum_saved=sum(z[-1]for z in T),top=T[:20],changes=T,seconds=time.monotonic()-t0)
 (HERE/'B-E35-PARTIAL-ANCHOR-UNIFORM-FIXEDPOINT-cap96.json').write_text(json.dumps(I,indent=2)+'\n');print({k:v if k not in ('profile','changes','top')else v[:4]for k,v in I.items()},flush=True)
if __name__=='__main__':run()
