"""Matched irregular exact stencils with simultaneous nested A/B projected leaves."""
from itertools import product
from pathlib import Path
from fractions import Fraction as F
from random import Random
import json,sys,time
from scout_E35_joint_rectangular_outer_frontier import rank_table,term
from scout_E35_one_defect_outer_frontier import r1,RULES,winograd_certificate,ROOT,HERE,support,read,check
from scout_E35_double_staircase_outer_palette import candidate,fields
from E35_staircase_A_cohort_optimality import schedule,B_schedule

from scout_E35_triple_staircase_outer_palette import newterm as prior_term
from E35_joint_C_B_deadline_flow import optimal

def newterm(L,V,U):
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
        if C<4:continue
        A=tuple(band(a,s,K[a]-j)for j in range(d-1));B=tuple(min(d,band(b,a,K[b]-j)-1)for j in range(W));A=tuple(v for v in A if v)
        Z=tuple(band(b,s,K[b]-j)for j in range(K[b]));cs=1+max((i for i,z in enumerate(Z)if z),default=0)
        if cs<2:continue
        Cstep=Z[:max(cs,W)]
        upper_B,*_=B_schedule(B,d)
        for u in range(1,min(max(Cstep[1:]),(C-2)//2,d-2)+1):
            el=u if C>=2*u+3 else u-1
            gA,*_=schedule([max(0,w-u)for w in A],d)
            rough=[min(u,w)*(2 if j<W else 3) for j,w in enumerate(Cstep)if j];rough.sort(reverse=True)
            if r1(d)-base-gA-upper_B-sum(rough[:d-3])>=ans:continue
            v,plan=optimal(d,B,Cstep,u,el)
            z=r1(d)-base-gA-v
            if z<ans:
                ans=z;R=dict(shape=K,native_axes=(s,a,b),A_widths=A,B_heights=B,C_width=C,C_extra_widths=Cstep[1:cs],C_narrow_width=u,flow_assignment=plan,rank=z,reference=q)
    return q,ans,R

def run(budget=40):
    t0=time.monotonic();L0=rank_table();J=json.loads((HERE/'B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-cap96-budget20.json').read_text());A=L0.copy()
    from scout_E35_joint_rectangular_outer_frontier import close
    for k,r,p in J['all_same_stencil_old_updates']:k=tuple(k);A[k]=min(A[k],r)
    for W in J['wins']:k=tuple(W['sorted_shape']);A[k]=min(A[k],W['new'])
    L=close(A);S=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text());lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
    P={};count=hit=0;ok=[];same=[];skips=[]
    # Add every exact placement that won before the nested C method.
    candidates=[]
    for fname in ('B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96-wider.json','B-E35-NESTED-BAND-OUTER-FRONTIER-cap96.json','B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-cap96-budget20.json'):
        if not (HERE/fname).exists():continue
        for J in (K0:=json.loads((HERE/fname).read_text())).get('results',K0.get('wins',[])):
            if isinstance(J.get('outer'),str) and 'widths' in J:candidates.append((J['outer'],tuple(map(tuple,J['widths']))))
    for k,Y in enumerate(S):
        f=Y['file'];Q=tuple(Y['shape']);m=max(Q)
        if max(Q)>5 or min(Q)==1:continue
        if f in ('Strassen','Winograd'):
            T=RULES if f=='Strassen'else winograd_certificate()['outer_signs'];T=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T)
        else:T=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(Q,lib[f]))
        try:check(T,Q)
        except AssertionError:skips.append(f);continue
        G=support(T,Q);stat=[0,0];ex=[]
        seen=set();X0=[(W,tuple(map(sum,W)))for F,W in candidates if F==f];X0.extend(x for d in range(5,96//(2*m)+1)for x in fields(Q,d,k*572471,budget))
        for W,D in X0:
            if W in seen:continue
            seen.add(W)
            X=tuple(sorted(D));A=P.setdefault(X,[L[X],L[X],None,None]);count+=1;stat[0]+=1
            R=[newterm(L,V,W)for V in G];o=sum(x for x,y,z in R);n=sum(y for x,y,z in R)
            if o>n:
                hit+=1;stat[1]+=1
                if len(ex)<2:ex.append((D,o,n,L[X]))
            if o<A[0]:A[0]=o;A[2]=dict(outer=f,widths=W,shape=D)
            if n<A[1]:A[1]=n;A[3]=dict(outer=f,widths=W,shape=D,repairs=[dict(term=j,**z)for j,(x,y,z)in enumerate(R)if z])
        ok.append(dict(file=f,shape=Q,checks=stat[0],local_better=stat[1],sample=ex));print(k,Path(f).name,stat,count,hit,round(time.monotonic()-t0,1),flush=True)
    V=[dict(sorted_shape=X,old=a,new=b,gain=a-b,**N)for X,(a,b,O,N)in P.items()if b<a];V.sort(key=lambda t:(-t['gain'],t['sorted_shape']))
    J=dict(placements=count,formats=len(P),same_stencil_local_gains=hit,strict=len(V),wins=V,all_same_stencil_old_updates=[(X,a,O)for X,(a,b,O,N)in P.items()if a<L[X]],verified_sources=ok,excluded=skips,seconds=time.monotonic()-t0,scope='matched same exact stencils/widths, prior triple staircase, including its 103 recursive gains; new exact joint physical B/C flow reassigns contested positions under shared bases')
    (HERE/f'B-E35-COUPLED-B-C-FLOW-OUTER-PALETTE-cap96-budget{budget}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('wins','verified_sources','all_same_stencil_old_updates')else v[:4]for k,v in J.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 40)
