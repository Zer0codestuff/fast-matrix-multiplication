"""Partial lower C anchor/bridges retained on the same strong prior outer incumbents."""
from functools import lru_cache
from fractions import Fraction as F
import json,time,sys
from scout_E35_A_C_biaggregate_outer import term as pterm,support,r1,RULES,winograd_certificate,rank_table,HERE,ROOT,read,check
from compare_B_mask_projection_fixedpoint import close
from E35_joint_C_B_deadline_flow import optimal_partial_anchor,optimal,optimal_full_anchor
from E35_staircase_A_cohort_optimality import B_schedule
@lru_cache(maxsize=6000)
def flow(d,B,C,u,aggregate=False,raw=None,ordinal=None):return optimal_partial_anchor(d,B,C,u,aggregate,raw,ordinal)

def term(L,V,U,extended=False,upper=False):
    p,q,Q=pterm(L,V,U)
    K=tuple(min(max(U[i][a]for a,b in V[i]),max(U[i][b]for a,b in V[(i+2)%3]))for i in range(3));X=tuple(sorted(K));R=None;best=q
    if X[-1]%2==0 or X[0]<10 or not X[0]+1==X[1]==X[2]:return q,q,None
    def band(k,j,t):
        if j==(k+1)%3:h=max(U[j][b]for a,b in V[k]if U[k][a]>=t)
        else:h=max(U[j][a]for a,b in V[j]if U[k][b]>=t)
        return max(0,K[j]-h)
    d=X[-1]//2;s=K.index(X[0]);i,j=(s+1)%3,(s+2)%3
    for a,b in ((i,j),(j,i)):
        w=band(b,s,K[b]);W=band(a,b,K[a]);base=d*(w+W+int(w==2*d))
        B=tuple(min(d,band(b,a,K[b]-j)-1)for j in range(W));assert all(z>=0 for z in B)
        C0=tuple(band(b,s,K[b]-j)for j in range(K[b]));cs=1+max((i for i,z in enumerate(C0)if z),default=0)
        if cs<2 or w<2:continue
        C=C0[:max(cs,W)]
        f=sum(c>=d for c in C)
        if f>=2:
            v,plan,j=optimal_full_anchor(d,B,(d,)*f)
            q=min(q,r1(d)-d*(W+1)-v)
        upp=B_schedule(B,d)[0]
        A=tuple(max(0,band(a,s,K[a]-j))for j in range(d-2));A=tuple(c for c in A if c)
        for u in range(1,min(d-2,w//2,max(C[1:]))+1):
            X0=tuple(min(c,u)for c in C)
            caps=[(2*c+1)if j<W else (3*c+1)for j,c in enumerate(X0)if j and c]
            acap=min(w,d+u)-1
            A0=tuple(min(c,acap)for c in A)if extended and w>=2*u+2 else ()
            from E35_staircase_A_cohort_optimality import schedule
            gA=schedule([max(0,c-u)for c in A0],d)[0]if A0 else 0
            if r1(d)-base-upp-sum(sorted(caps,reverse=True)[:d-3])-2*max(X0[1:])-max(gA,1+len(caps)if extended else 0)-(3*d+2 if upper else 0)>=best:continue
            ell=min(d-3,u-int(w==2*u));v0,plan=optimal(d,B,X0,u,ell,exterior_bonus=extended)
            q=min(q,r1(d)-base-v0)
            for i0 in range(1+int(bool(gA))):
                v,plan,anchor,at=flow(d,B,X0,u,extended and not i0);cur=r1(d)-base-v-gA*i0
                if upper:
                    q=min(q,cur)
                    v,plan,anchor,at=flow(d,B,X0,u,extended and not i0,C,min(d,w-u)if i0 else None)
                    cur=r1(d)-base-v-gA*i0
                rm=dict(leaf=K,native_axes=(s,a,b),d=d,C_width=w,C_extra_widths=C[1:cs],B_heights=B,A_widths=A0 if i0 else (),anchor_position=anchor,anchor_short=at,lower_width=u,flow_assignment=plan,exterior_aggregate_pricing=extended and not i0,upper_anchor=upper,rank=cur)
                if cur<best:best=cur;R=rm
    return q,min(q,best),R if best<q else None

def run(do_perturb=1,extended=False,upper=False):
 t0=time.monotonic();L=rank_table();S=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text());lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
 J=[json.loads((HERE/f).read_text())for f in ('B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-v2-cap96-budget20.json','B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-relaxed-cap96-budget12.json','B-E35-C-LOWER-COLUMN-AGGREGATE-OUTER-PALETTE-cap96.json')]
 seeds=[]
 for W in J:
    for k,r,p in W['all_same_stencil_old_updates']:k=tuple(k);L[k]=min(L[k],r)
    for P in W['wins']:
        k=tuple(P['sorted_shape']);L[k]=min(L[k],P['new']);seeds.append((P['outer'],tuple(map(tuple,P['widths']))))
 L=close(L);Base={};count=hit=0;ok=[];local=[]
 for Y in S:
    f=Y['file'];Q=tuple(Y['shape']);initial=[V for ff,V in seeds if ff==f]
    if not initial:continue
    A=set(initial)
    if do_perturb:
      for W in initial:
        for i,w in enumerate(W):
          for x in range(len(w)):
            for y in range(x):
              for s in(-2,-1,1,2):
                v=list(w);v[x]+=s;v[y]-=s
                if min(v)>0:A.add(tuple(tuple(v)if j==i else a for j,a in enumerate(W)))
    if f in ('Strassen','Winograd'):
        T=RULES if f=='Strassen'else winograd_certificate()['outer_signs'];T=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T)
    else:T=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(Q,lib[f]))
    check(T,Q);G=support(T,Q);z=0
    for W in sorted(A):
        D=tuple(map(sum,W));K=tuple(sorted(D));X=Base.setdefault(K,[L[K],L[K],None,None]);count+=1
        R=[term(L,V,W,extended,upper)for V in G];o=sum(x for x,y,z in R);n=sum(y for x,y,z in R);R0=dict(outer=f,widths=W,shape=D,repairs=[dict(term=j,**z)for j,(x,y,z) in enumerate(R)if z])
        if o>n:hit+=1;z+=1;local.append(dict(old=o,new=n,portfolio=L[K],**R0))
        if o<X[0]:X[0]=o;X[2]=dict(outer=f,widths=W,shape=D)
        if n<X[1]:X[1]=n;X[3]=R0
    ok.append((f,len(A),z));print(f,len(A),z,count,hit,flow.cache_info().currsize,round(time.monotonic()-t0,1),flush=True)
 V=[dict(sorted_shape=K,old=o,new=n,gain=o-n,**W)for K,(o,n,P,W)in Base.items()if n<o];V.sort(key=lambda t:(-t['gain'],t['sorted_shape']))
 local.sort(key=lambda t:(t['new']-t['old'],t['new']-t['portfolio']))
 J0=dict(placements=count,formats=len(Base),three_and_exterior_aggregate=extended,upper_anchor=upper,same_stencil_local_gains=hit,strict=len(V),wins=V,examples=local[:30],verified_sources=ok,seconds=time.monotonic()-t0,scope='same relaxed/lower/exterior-aggregate prior and ordinary per-position exact flow and full-lower anchor option; only partial C anchor/bridges added; same outer stencils and perturbations')
 (HERE/(f'B-E35-PARTIAL-ANCHOR-OUTER-cap96-perturb{do_perturb}'+('-upper.json'if upper else '-three.json'if extended else '.json'))).write_text(json.dumps(J0,indent=2)+'\n');print({k:v if k not in ('wins','verified_sources','examples')else v[:4]for k,v in J0.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 1,'--three' in sys.argv[2:] or '--upper' in sys.argv[2:],'--upper' in sys.argv[2:])
