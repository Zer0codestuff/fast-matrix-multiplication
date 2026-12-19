"""Large uneven projected odd-leaf stencils on squares and square neighbours."""
from itertools import product,permutations
from pathlib import Path
import json,sys,time
from scout_E35_triple_staircase_outer_palette_v2 import newterm,support,r1,RULES,winograd_certificate,rank_table,HERE
from compare_B_mask_projection_fixedpoint import close
from E35_joint_C_B_deadline_flow import optimal

def flow_lower(L,V,U):
    p,q,Q=newterm(L,V,U)
    K=tuple(min(max(U[i][a]for a,b in V[i]),max(U[i][b]for a,b in V[(i+2)%3]))for i in range(3));X=tuple(sorted(K))
    if X[-1]%2==0 or X[0]<10 or not X[0]+1==X[1]==X[2]:return q,q,None
    def band(k,j,t):
        if j==(k+1)%3:h=max(U[j][b]for a,b in V[k]if U[k][a]>=t)
        else:h=max(U[j][a]for a,b in V[j]if U[k][b]>=t)
        return max(0,K[j]-h)
    d=X[-1]//2;s=K.index(X[0]);i,j=(s+1)%3,(s+2)%3;ans=q;R=None
    for a,b in ((i,j),(j,i)):
        C=band(b,s,K[b]);W=band(a,b,K[a]);
        if C<d:continue
        B=tuple(min(d,band(b,a,K[b]-j)-1)for j in range(W));Z=tuple(min(d,band(b,s,K[b]-j))for j in range(K[b]));cs=1+max((i for i,z in enumerate(Z)if z),default=0)
        if cs<2:continue
        Cstep=Z[:max(cs,W)]
        rough=[min(d,w)*3+2 for j,w in enumerate(Cstep)if j];rough.sort(reverse=True)
        rb=r1(d)-d*W-d
        if rb-sum(rough[:d-3])-sum(sorted((2*w+1 for w in B),reverse=True)[:d-2])>=ans:continue
        v,plan=optimal(d,B,Cstep,d,d-3,alllower=True);z=rb-v
        if z<ans:
            ans=z;R=dict(shape=K,native_axes=(s,a,b),A_widths=(),B_heights=B,C_width=d,C_extra_widths=Cstep[1:cs],C_narrow_width=d,flow_assignment=plan,rank=z,reference=q)
    return q,ans,R

def run():
 t0=time.monotonic();L=rank_table();J=json.loads((HERE/'B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-cap96-budget20.json').read_text());A=L.copy()
 for k,r,p in J['all_same_stencil_old_updates']:k=tuple(k);A[k]=min(A[k],r)
 for W in J['wins']:k=tuple(W['sorted_shape']);A[k]=min(A[k],W['new'])
 L=close(A);S=[]
 for name,T in [('Strassen',RULES),('Winograd',winograd_certificate()['outer_signs'])]:S.append((name,support([(a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T],(2,2,2))))
 P={};total=replace=nmat=0
 small_offsets=tuple(z for z in product(range(3),repeat=3) if z[0]==0)
 for d in range(5,32):
    n=2*d+1
    for N in range(3*d-1,min(4*d,96)+1):
      for eps in small_offsets:
        D=tuple(N+e for e in eps)
        if max(D)>96:continue
        K0=tuple(sorted(D));A=P.setdefault(K0,[L[K0],L[K0],L[K0],None,None]);nmat+=1
        W0=tuple((a,v-a)for a,v in zip((2*d,n,n),D,strict=True))
        if not all(0<b<=a for a,b in W0):continue
        for W in product(*[(x,x[::-1])if x[0]!=x[1]else[x]for x in W0]):
            for name,T in S:
                R=[flow_lower(L,V,W) for V in T];total+=1;prior=sum(r for r,_,z in R);rank=sum(r for _,r,z in R);replace+=sum(v is not None for x,y,v in R)
                if prior<A[1]:A[1]=prior;A[3]={'widths':W,'outer':name,'shape':D}
                if rank<A[2]:A[2]=rank;A[4]={'widths':W,'outer':name,'shape':D,'new_repairs':[dict(term=j,**z)for j,(x,y,z)in enumerate(R)if z]}
    print('d',d,'checked',total,'patches',replace,'elapsed',round(time.monotonic()-t0,1),flush=True)
 V=[dict(sorted_shape=k,old=o,new=n,gain=o-n,**W)for k,(b,o,n,P,W)in P.items()if n<o];V.sort(key=lambda t:(-t['gain'],t['sorted_shape']))
 B=[dict(sorted_shape=k,old=b,new=o,gain=b-o,**P)for k,(b,o,n,P,W)in P.items()if o<b];B.sort(key=lambda t:(-t['gain'],t['sorted_shape']))
 J0=dict(placements=total,distinct_shapes=len(P),raw_shapes=nmat,patch_count=replace,wins=V,strict=len(V),ordinary_new_shapes=B,underlying_strict=len(B),seconds=time.monotonic()-t0,scope='same uneven two-by-two exact Strassen/Winograd palette, square plus offsets ≤2, prior 103 recursive earlier mask gains; compares new all-lower flow against exact paired-B/C price and separately records stronger same-stencil adaptive candidates')
 (HERE/'B-E35-C-NEAR-CUBE-OUTER-CAP96.json').write_text(json.dumps(J0,indent=2)+'\n');print({k:v if k not in ('wins','ordinary_new_shapes')else v[:6]for k,v in J0.items()},flush=True)
if __name__=='__main__':run()
