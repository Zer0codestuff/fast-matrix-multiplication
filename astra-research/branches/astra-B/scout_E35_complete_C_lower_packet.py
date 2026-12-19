"""Extra large-strip C chart with ordinary L and one explicitly partial star2."""
from pathlib import Path
from itertools import product
import json,sys,time
from scout_E35_C_lower_free_short_outer import newterm,support,r1,winograd_certificate,rank_table,HERE
from compare_B_mask_projection_fixedpoint import close

def run():
 t0=time.monotonic();L=rank_table();J=[json.loads((HERE/f).read_text())for f in ('B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-v2-cap96-budget20.json','B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-relaxed-cap96-budget12.json')]
 for W in J:
    for k,r,p in W['all_same_stencil_old_updates']:k=tuple(k);L[k]=min(L[k],r)
    for P in W['wins']:k=tuple(P['sorted_shape']);L[k]=min(L[k],P['new'])
 L=close(L);T=support(tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in winograd_certificate()['outer_signs']),(2,2,2));W=[]
 for d in range(5,25):
    n=2*d+1
    for a0,b0,s in product(range(max(1,d-8),d+1),range(2*d-3,2*d+1),range(d-4,d)):
        X=((2*d,a0),(n,b0),(n,2*d-s));D=tuple(map(sum,X));K=tuple(sorted(D))
        if K[-1]>96:continue
        R=[newterm(L,U,X)[1]for U in T];r=r1(d);o=r-d-max(0,min(s,d-3))*(3*d+1);p=r-d-s*(3*d+1)+int(s==d-1)
        q0=sum(R[:5]+[min(R[5],o)]+R[6:]);q1=sum(R[:5]+[min(R[5],p)]+R[6:]);assert q1<=q0
        W.append(dict(shape=D,sorted_shape=K,d=d,extra=s,prior=min(L[K],q0),new=q1,leaf=p,old_layout=q0,palette=L[K],widths=X))
 W.sort(key=lambda t:(t['new']-t['prior'],t['sorted_shape']));Z=[w for w in W if w['new']<w['prior']]
 R=dict(cases=len(W),strict=len(Z),wins=Z,closest=W[:20],seconds=time.monotonic()-t0,scope='same Winograd widths and prior full-lower restriction, new remaining two C lower rows with a single absent raw edge, prior relaxed C band full recursion')
 (HERE/'B-E35-C-LOWER-COMPLETE-PACKET-OUTER-cap96.json').write_text(json.dumps(R,indent=2)+'\n');print({k:v if k not in ('wins','closest')else v[:4]for k,v in R.items()},flush=True)
if __name__=='__main__':run()
