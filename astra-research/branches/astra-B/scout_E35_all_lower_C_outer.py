"""All-lower C phase wins in large unequal Winograd output holes."""
from itertools import product
import json,sys,time
from scout_E35_triple_staircase_outer_palette import newterm,rank_table,HERE,support,RULES,winograd_certificate,r1
from compare_B_mask_projection_fixedpoint import close

def run():
 t0=time.monotonic();L=rank_table();J=json.loads((HERE/'B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-cap96-budget20.json').read_text());A=L.copy()
 for k,r,p in J['all_same_stencil_old_updates']:k=tuple(k);A[k]=min(A[k],r)
 for W in J['wins']:k=tuple(W['sorted_shape']);A[k]=min(A[k],W['new'])
 L=close(A);S=[]
 for name,T in [('Strassen',RULES),('Winograd',winograd_certificate()['outer_signs'])]:S.append((name,support([(a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T],(2,2,2))))
 P={};total=replace=nmat=0
 for d in range(5,24):
    n=2*d+1
    for a0,b0,c0 in product(range(d,2*d),range(n-2,n),range(d,2*d)):
        W0=((2*d,a0),(n,b0),(n,c0));D=tuple(map(sum,W0));K0=tuple(sorted(D))
        if K0[-1]>96:continue
        A=P.setdefault(K0,[L[K0],L[K0],None,None]);nmat+=1
        for W in product(*[(x,x[::-1])for x in W0]):
            for name,T in S:
                R=[newterm(L,V,W) for V in T];total+=1;prior=sum(r for _,r,z in R);rank=prior;mods=[]
                for g,V in enumerate(T):
                    K=tuple(min(max(W[i][a]for a,b in V[i]),max(W[i][b]for a,b in V[(i+2)%3]))for i in range(3));X=tuple(sorted(K))
                    if X!=(2*d,n,n):continue
                    t0x=K.index(2*d);i,j=(t0x+1)%3,(t0x+2)%3;r0=r1(d);o=R[g][1];best=None
                    for a,b in ((i,j),(j,i)):
                        def band(k,j,t):
                            if j==(k+1)%3:h=max(W[j][b]for a,b in V[k]if W[k][a]>=t)
                            else:h=max(W[j][a]for a,b in V[j]if W[k][b]>=t)
                            return max(0,K[j]-h)
                        C=band(b,t0x,K[b]);B=band(a,b,K[a]);
                        if B or C!=d:continue
                        v=max((s for s in range(d-2)if band(b,t0x,K[b]-s)>=d),default=0)
                        t=r0-d-v*(3*d+1)
                        if t<o:o=t;best=dict(term=g,leaf=K,native_axes=(t0x,a,b),C_width=d,C_extra_rows=v,C_narrow_width=d,rank=t,old=R[g][1])
                    if best:mods.append(best);rank-=R[g][1]-o;replace+=1
                if prior<A[0]:A[0]=prior;A[2]={'widths':W,'outer':name,'shape':D}
                if rank<A[1]:A[1]=rank;A[3]={'widths':W,'outer':name,'shape':D,'new_repairs':mods,'old_repairs':[dict(term=j,**z)for j,(x,y,z)in enumerate(R)if z and all(v['term']!=j for v in mods)]}
    print('d',d,'checked',total,'patches',replace,'elapsed',round(time.monotonic()-t0,1),flush=True)
 V=[dict(sorted_shape=k,old=o,new=n,gain=o-n,**W)for k,(o,n,P,W)in P.items()if n<o];V.sort(key=lambda t:(-t['gain'],t['sorted_shape']))
 J0=dict(placements=total,distinct_shapes=len(P),raw_shapes=nmat,patch_count=replace,wins=V,strict=len(V),seconds=time.monotonic()-t0,scope='same uneven two-by-two Strassen/Winograd palette, exact standard support and prior triple-staircase portfolio; ignores A mask in changed fully lower-C term')
 (HERE/'B-E35-C-ALL-LOWER-OUTER-CAP96.json').write_text(json.dumps(J0,indent=2)+'\n');print({k:v if k!='wins'else v[:6]for k,v in J0.items()},flush=True)
if __name__=='__main__':run()
