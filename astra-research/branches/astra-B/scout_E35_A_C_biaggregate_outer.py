"""Same-stencil joint A slot4 and exterior C slot5 row aggregation."""
from itertools import product
from pathlib import Path
from fractions import Fraction as F
import json,sys,time
from scout_E35_C_lower_uniform_column_aggregate_outer import term as prior_term,support,r1,RULES,winograd_certificate,rank_table,HERE,ROOT,read,check
from scout_E35_double_staircase_outer_palette import fields
from compare_B_mask_projection_fixedpoint import close
from E35_staircase_A_cohort_optimality import schedule

def term(L,V,U):
    p,q,Q=prior_term(L,V,U)
    K=tuple(min(max(U[i][a]for a,b in V[i]),max(U[i][b]for a,b in V[(i+2)%3]))for i in range(3));X=tuple(sorted(K))
    if X[-1]%2==0 or X[0]<10 or not X[0]+1==X[1]==X[2]:return q,q,None
    def band(k,j,t):
        if j==(k+1)%3:h=max(U[j][b]for a,b in V[k]if U[k][a]>=t)
        else:h=max(U[j][a]for a,b in V[j]if U[k][b]>=t)
        return max(0,K[j]-h)
    d=X[-1]//2;s=K.index(X[0]);i,j=(s+1)%3,(s+2)%3;ans=q;R=None
    for a,b in ((i,j),(j,i)):
        C=band(b,s,K[b]);W=band(a,b,K[a]);base=d*(W+C)+d*int(C==2*d)
        A=tuple(v for v in (band(a,s,K[a]-j)for j in range(d-1))if v)
        if not A:continue
        for cs in range(d-2):
          Csmall=band(b,s,K[b]-cs)if cs else 0
          if cs and not Csmall:break
          for u in range(1 if cs else 0,min(Csmall,max(0,(C-2)//2),d-2)+1):
            v=tuple(max(0,w-u)for w in A);gA,steps,match=schedule(v,d);n=sum(h is not None for h in match)
            wider_lower=max(u,C-d);a_extra=max(0,n-wider_lower)
            e=u if C>=2*u+3 else max(0,u-1);inside=min(cs,max(W-1,0));outside=cs-inside;bmatch=min(cs,e)
            gC=u*(cs+outside)+u*min(bmatch,inside)+(u-1)*max(bmatch-inside,0)
            c_extra=max(0,bmatch-inside) if len(A)<=d-5 else 0
            z=r1(d)-base-gA-gC-a_extra-c_extra
            if z<ans:
                ans=z;R=dict(shape=K,native_axes=(s,a,b),A_widths=A,B_heights=(0,)*W,C_width=C,C_extra_rows=cs,C_narrow_width=u,guaranteed_C_bonus=gC,exterior_C_slot5=c_extra,interior_A_slot4=a_extra,rank=z,reference=q)
    return q,ans,R

def run(budget=4):
 t0=time.monotonic();L=rank_table();S=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text());lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
 J=[json.loads((HERE/f).read_text())for f in ('B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-v2-cap96-budget20.json','B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-relaxed-cap96-budget12.json','B-E35-C-LOWER-COLUMN-AGGREGATE-OUTER-PALETTE-cap96.json')]
 seeds=[]
 for W in J:
    for k,r,p in W['all_same_stencil_old_updates']:k=tuple(k);L[k]=min(L[k],r)
    for P in W['wins']:
        k=tuple(P['sorted_shape']);L[k]=min(L[k],P['new']);seeds.append((P['outer'],tuple(map(tuple,P['widths']))))
 J0=json.loads((HERE/'B-E35-THREE-BAND-OUTER-PATTERNS-cap96.json').read_text())
 for P in J0['winners']:seeds.append((P['outer'],tuple(map(tuple,P['widths']))))
 L=close(L);Base={};count=hit=0;ok=[]
 for ix,Y in enumerate(S):
    f=Y['file'];Q=tuple(Y['shape']);m=max(Q);initial=[V for ff,V in seeds if ff==f]
    if m>5:continue
    A=set(initial)
    for d in range(5,96//(2*m)+1):A.update(W for W,D in fields(Q,d,ix*572471,budget))
    if not A:continue
    if f in ('Strassen','Winograd'):
        T=RULES if f=='Strassen'else winograd_certificate()['outer_signs'];T=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T)
    else:T=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(Q,lib[f]))
    check(T,Q);G=support(T,Q);z=0
    for W in sorted(A):
        D=tuple(map(sum,W));K=tuple(sorted(D));X=Base.setdefault(K,[L[K],L[K],None,None]);count+=1
        R=[term(L,V,W)for V in G];o=sum(x for x,y,z in R);n=sum(y for x,y,z in R)
        if o>n:hit+=1;z+=1
        if o<X[0]:X[0]=o;X[2]=dict(outer=f,widths=W,shape=D)
        if n<X[1]:X[1]=n;X[3]=dict(outer=f,widths=W,shape=D,repairs=[dict(term=j,**z)for j,(x,y,z)in enumerate(R)if z])
    ok.append((f,len(A),z));print(f,len(A),z,count,hit,round(time.monotonic()-t0,1),flush=True)
 V=[dict(sorted_shape=K,old=o,new=n,gain=o-n,**W)for K,(o,n,P,W)in Base.items()if n<o];V.sort(key=lambda t:(-t['gain'],t['sorted_shape']))
 J=dict(placements=count,formats=len(Base),same_stencil_local_gains=hit,strict=len(V),wins=V,verified_sources=ok,seconds=time.monotonic()-t0,scope='same older complete relaxed C and exterior-aggregate portfolio; only counts new A-slot4 diagonals and safely simultaneous C-slot5 exterior rows, uses row-only B mask')
 (HERE/'B-E35-A-C-BIAGGREGATE-OUTER-PALETTE-cap96.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('wins','verified_sources')else v[:6]for k,v in J.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 4)
