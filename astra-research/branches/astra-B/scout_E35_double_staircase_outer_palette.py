"""Matched irregular exact stencils with simultaneous nested A/B projected leaves."""
from itertools import product
from pathlib import Path
from fractions import Fraction as F
from random import Random
import json,sys,time
from scout_E35_joint_rectangular_outer_frontier import rank_table,term
from scout_E35_one_defect_outer_frontier import r1,RULES,winograd_certificate,ROOT,HERE,support,read,check
from E35_staircase_A_cohort_optimality import schedule,B_schedule

def candidate(L,V,U):
    p,q,Q=term(L,V,U)
    K=tuple(min(max(U[i][a]for a,b in V[i]),max(U[i][b]for a,b in V[(i+2)%3]))for i in range(3));X=tuple(sorted(K))
    if X[-1]%2==0 or X[0]<10 or not X[0]+1==X[1]==X[2]:return q,q,None
    def band(k,j,t):
        if j==(k+1)%3:h=max(U[j][b]for a,b in V[k]if U[k][a]>=t)
        else:h=max(U[j][a]for a,b in V[j]if U[k][b]>=t)
        return max(0,K[j]-h)
    d=X[-1]//2;s=K.index(X[0]);i,j=(s+1)%3,(s+2)%3;ans=q;R=None
    for a,b in ((i,j),(j,i)):
        C=band(b,s,K[b]);W=band(a,b,K[a]);base=d*(W+C)+d*int(C==2*d)
        A=tuple(band(a,s,K[a]-j)for j in range(d-1));B=tuple(min(d,band(b,a,K[b]-j)-1)for j in range(W))
        assert all(w>=0 for w in (*A,*B)) and all(x>=y for G in (A,B)for x,y in zip(G,G[1:]))
        A=tuple(v for v in A if v);ga,aa,_=schedule(A,d);gb,*_=B_schedule(B,d)
        z=r1(d)-base-ga-gb
        if z<ans:
            ans=z;R=dict(shape=K,native_axes=(s,a,b),A_widths=A,B_heights=B,C_width=C,rank=z,reference=q)
    return q,ans,R

def fields(Q,d,seed,budget):
    rng=Random(seed+113*d);seen=set()
    for short in range(3):
        D=tuple(2*d+int(i!=short)for i in range(3))
        if max(q*(n-1)+1 for q,n in zip(Q,D,strict=True))>96:continue
        # Balanced extremes and two deeper irregular strata, always leaving a full high block.
        for _ in range(budget):
            mode=rng.randrange(4);U=[]
            for k,(q,n) in enumerate(zip(Q,D,strict=True)):
                C=(0,1) if mode==0 else (0,1,2) if mode==1 else (0,1,2,3)if mode==2 else (0,1,2,3,max(4,d//2))
                W=[n-rng.choice(C)for i in range(q)];W[rng.randrange(q)]=n;U.append(tuple(W))
            U=tuple(U);T=tuple(map(sum,U))
            if max(T)>96 or U in seen:continue
            seen.add(U);yield U,T

def run(budget=150):
    t0=time.monotonic();L=rank_table();S=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text());lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
    P={};count=hit=0;ok=[];same=[];skips=[]
    for k,Y in enumerate(S):
        f=Y['file'];Q=tuple(Y['shape']);m=max(Q)
        if max(Q)>5 or min(Q)==1:continue
        if f in ('Strassen','Winograd'):
            T=RULES if f=='Strassen'else winograd_certificate()['outer_signs'];T=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T)
        else:T=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(Q,lib[f]))
        try:check(T,Q)
        except AssertionError:skips.append(f);continue
        G=support(T,Q);stat=[0,0];ex=[]
        for d in range(5,96//(2*m)+1):
            for W,D in fields(Q,d,k*572471,budget):
                X=tuple(sorted(D));A=P.setdefault(X,[L[X],L[X],None,None]);count+=1;stat[0]+=1
                R=[candidate(L,V,W)for V in G];o=sum(x for x,y,z in R);n=sum(y for x,y,z in R)
                if o>n:
                    hit+=1;stat[1]+=1
                    if len(ex)<2:ex.append((D,o,n,L[X]))
                if o<A[0]:A[0]=o;A[2]=dict(outer=f,widths=W,shape=D)
                if n<A[1]:A[1]=n;A[3]=dict(outer=f,widths=W,shape=D,repairs=[dict(term=j,**z)for j,(x,y,z)in enumerate(R)if z])
        ok.append(dict(file=f,shape=Q,checks=stat[0],local_better=stat[1],sample=ex));print(k,Path(f).name,stat,count,hit,round(time.monotonic()-t0,1),flush=True)
    V=[dict(sorted_shape=X,old=a,new=b,gain=a-b,**N)for X,(a,b,O,N)in P.items()if b<a];V.sort(key=lambda t:(-t['gain'],t['sorted_shape']))
    J=dict(placements=count,formats=len(P),same_stencil_local_gains=hit,strict=len(V),wins=V,verified_sources=ok,excluded=skips,seconds=time.monotonic()-t0,scope='matched same exact stencils and widths; older reference already includes rectangular A/B, plus cap96 recursive 632-format mask portfolio and triple bands; only adds A/B staircase and B boundary19 e_X cohort')
    (HERE/f'B-E35-DOUBLE-STAIRCASE-OUTER-PALETTE-cap96-budget{budget}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('wins','verified_sources')else v[:4]for k,v in J.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 150)
