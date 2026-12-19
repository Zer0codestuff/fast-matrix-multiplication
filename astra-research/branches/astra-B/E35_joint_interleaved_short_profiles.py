"""Exact short-axis flag profile optimiser; assignments encoded by physical lower ordinals."""
from functools import lru_cache
from pathlib import Path
from random import Random
import sys,json,time
from E35_joint_C_B_deadline_flow import optimal
from E35_staircase_A_cohort_optimality import schedule

def profiles(wc,u,checkpoints):
    """One representative per vector of prefix lower counts at all deadlines."""
    L=[0]+sorted(set(x for x in checkpoints if 0<x<wc))+[wc]
    def go(j,left):
        if j==len(L)-1:
            if not left:yield ()
            return
        x,y=L[j:j+2]
        for k in range(max(0,left-(wc-y)),min(y-x,left)+1):
            for T in go(j+1,left-k):yield tuple(range(x+1,x+k+1))+T
    return go(0,u)

def best(d,A,B,C,max_lower=None):
    assert C and len(C)>=len(B) and all(0<=a<=2*d for a in (*A,*C));W=C[0];U=min(d-2,(W-2)//2)
    if max_lower is not None:U=min(U,max_lower)
    @lru_cache(None)
    def flow(B,C,u,e):return optimal(d,B,C,u,e)
    def value(p,ignore_A=False):
        u=len(p);e=min(u,d-3) if ignore_A else u if W>=2*u+3 else max(0,u-1)
        v=tuple(a-sum(j<=a for j in p)for a in A);c=(W,)+tuple(sum(j<=x for j in p)for x in C[1:]);gA,steps,match=schedule(v,d)if not ignore_A else (0,(),());g,plan=flow(B,c,u,e)
        return gA+g,dict(lower_positions=p,scores=(gA,g),A_effective=v,C_effective=c,B_schedule=plan,A_schedule=match,ignore_A=ignore_A)
    old=value(());Q=old;cnt=0
    for u in range(1,min(d-1,W//2)+1):
        v,plan=value(tuple(range(1,u+1)),True)
        if v>old[0]:old=(v,plan)
    Q=old
    for u in range(1,U+1):
        v,plan=value(tuple(range(1,u+1)))
        if old is None or v>old[0]:old=(v,plan)
        for P in profiles(W,u,(*A,*C[1:])):
            v,plan=value(P);cnt+=1
            if Q is None or v>Q[0]:Q=(v,plan)
    return (old,Q,cnt,flow.cache_info().currsize) if old else (None,None,0,0)

def demo():
 t0=time.monotonic();rr=Random(62065018);N=150;V=[];d=8
 fixtures=[((8,6,5,3,2),(8,8,5,2,1),(14,6,6,5,4,2)),((8,7,5,3),(4,4,3,2,1),(14,9,7,6,4,3)),((10,7,5,4,2),(6,4,3),(14,8,7,5,4,2))]
 for _ in range(N):
    W=rr.randrange(6,16);B=tuple(sorted((rr.randrange(1,d+1)for _ in range(rr.randrange(1,7))),reverse=True));C=(W,)+tuple(sorted((rr.randrange(1,W+1)for _ in range(rr.randrange(2,7))),reverse=True));C=C+(0,)*max(0,len(B)-len(C));A=tuple(sorted((rr.randrange(1,d+1)for _ in range(rr.randrange(1,7))),reverse=True));fixtures.append((A,B,C))
 for A,B,C in fixtures:
    old,Q,count,flows=best(d,A,B,C);assert Q[0]>=old[0]
    if Q[0]>old[0]:V.append(dict(d=d,A=A,B=B,C=C,old=old,new=Q,gain=Q[0]-old[0],profiles=count,unique_networks=flows))
 V.sort(key=lambda x:(-x['gain'],x['A'],x['B'],x['C']));J=dict(fixtures=len(fixtures),strict=len(V),wins=V,seconds=time.monotonic()-t0,scope='same A/B/C masks, same tensor-coordinate stars and matched exact flow, only short upper/lower slot interleaving changes')
 Path('B-E35-INTERLEAVED-SHORT-SLOT-PILOT.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k!='wins'else v[:3]for k,v in J.items()},flush=True)
if __name__=='__main__':demo()
