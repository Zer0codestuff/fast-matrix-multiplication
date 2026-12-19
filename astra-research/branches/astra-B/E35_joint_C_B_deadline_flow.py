"""Exact joint assignment of overlapping E35 B/C staircase positions.

Input heights are for extra B left rows and missing C short columns
of successive physical output-axis positions (position 0 is X).
Only the stated compatible normal-star allocation model is optimized.
"""
from dataclasses import dataclass
from typing import Optional
import itertools,json,sys,time
from pathlib import Path
@dataclass
class Edge:
    dest:int
    rev:int
    cap:int
    cost:int
    key:object=None

class Flow:
    def __init__(self):self.G=[]
    def node(self):i=len(self.G);self.G.append([]);return i
    def edge(self,a,b,n,c,k=None):
        x=Edge(b,len(self.G[b]),n,c,k);y=Edge(a,len(self.G[a]),0,-c)
        self.G[a].append(x);self.G[b].append(y);return x
    def solve(self,src,dst):
        F=0;n=len(self.G)
        # Successive shortest augmenting paths; stop before zero or positive
        # cost paths because assignments can be omitted. Residual graph edges
        # permit displacement, so this is not greedy per physical position.
        while True:
            D=[10**9]*n;P=[None]*n;D[src]=0
            for _ in range(n-1):
                improve=False
                for i,V in enumerate(self.G):
                    if D[i]>=10**9:continue
                    for j,e in enumerate(V):
                        b=e.dest;z=D[i]+e.cost
                        if e.cap and z<D[b]:D[b]=z;P[b]=(i,j);improve=True
                if not improve:break
            if D[dst]>=0:return -F
            t=dst;k=0
            while t!=src:
                i,j=P[t];e=self.G[i][j];e.cap-=1;self.G[t][e.rev].cap+=1;t=i;k+=1;assert k<n
            F+=D[dst]

def optimal(d,B,C,u,eligible=None,alllower=False,exterior_bonus=False):
    assert d>=5 and u>=0 and len(C)>=len(B) and all(0<=b<=d for b in B)
    eligible=u if eligible is None else eligible;assert 0<=eligible<=u and (u<=d-1 or alllower and u==d)
    g=Flow();src=g.node();dst=g.node();co={};typed=[]
    for key,cap,inside in (('B',d-2,d-2),('C',d-3,eligible),('X',1,0)):
        sink=g.node();g.edge(sink,dst,cap,0);dummy=g.node();g.edge(dummy,sink,cap,0);pots=[]
        for k in range(1,inside+1):
            v=g.node();g.edge(v,sink,1,0);pots.append((k,v))
        co[key]=(dummy,pots)
    for j,c in enumerate(C):
        q=g.node();g.edge(src,q,1,0)
        if j<len(B):
            b=B[j]
            if b:
                dummy,pots=co['B'];v=b+int(b==d)
                typed.append(g.edge(q,dummy,1,-v,('B',j,None,v)))
                for k,pos in pots:
                    if k<=b:typed.append(g.edge(q,pos,1,-v-b,('B',j,k,v+b)))
                typed.append(g.edge(q,co['X'][0],1,-b,('X',j,None,b)))
        if j and c:
            c=min(c,u);inside=j<len(B)
            if not c:continue
            assert not (exterior_bonus and alllower)
            v=c if inside else 2*c;v+=(1 if inside else 2)*int(alllower and c==d);bonus=c if inside else c-1+int(exterior_bonus);dummy,pots=co['C']
            typed.append(g.edge(q,dummy,1,-v,('C',j,None,v)))
            for k,pos in pots:
                if k<=c:typed.append(g.edge(q,pos,1,-v-bonus,('C',j,k,v+bonus)))
    r=g.solve(src,dst);chosen=[v.key for v in typed if not v.cap];cur=sum(q[-1]for q in chosen)
    assert r==cur and len({j for k,j,a,w in chosen})==len(chosen)
    return r,chosen

def optimal_full_anchor(d,B,C,anchor=None):
    """Full lower widths; C anchor can use the regular g0 B carrier when inside."""
    assert d>=5 and all(c==d for c in C)and 2<=len(C)<=2*d+1 and len(B)<=2*d+1
    if anchor is None:
        # Inside positions with equal B deadlines have identical compatible role lists.
        J={None:len(C)-1}if len(B)<len(C)else{}
        for j in range(1,min(len(B),len(C))):J[B[j]]=j
        assert J
        return max((optimal_full_anchor(d,B,C,j)for j in J.values()),key=lambda z:(z[0],z[2]))
    assert 1<=anchor<len(C)
    g=Flow();src=g.node();dst=g.node();co={};typed=[]
    for key,cap,inside in (('B',d-3,d-3),('C',d-1,0),('X',1,0)):
        sink=g.node()
        if key=='C':
            g.edge(sink,dst,cap-1,0);g.edge(sink,dst,1,1) # raw h2 is last, one old deleted edge
        else:g.edge(sink,dst,cap,0)
        dummy=g.node();g.edge(dummy,sink,cap,0);pots=[]
        for k in range(1,inside+1):
            v=g.node();g.edge(v,sink,1,0);pots.append((k,v))
        co[key]=(dummy,pots)
    for j in range(max(len(B),len(C))):
        if j==anchor:continue
        q=g.node();g.edge(src,q,1,0)
        if j<len(B)and (b:=B[j]):
            dummy,pots=co['B'];v=b+int(b==d)
            typed.append(g.edge(q,dummy,1,-v,('B',j,None,v)))
            for k,pos in pots:
                if k<=b:typed.append(g.edge(q,pos,1,-v-b,('B',j,k,v+b)))
            typed.append(g.edge(q,co['X'][0],1,-b,('X',j,None,b)))
        if 0<j<len(C):
            # +1 each from edge(h,0) slot11 since both rows are masked.
            v=2*d+2 if j<len(B)else 3*d+2
            typed.append(g.edge(q,co['C'][0],1,-v,('C',j,None,v)))
    r=g.solve(src,dst);chosen=[v.key for v in typed if not v.cap]
    assert r==sum(q[-1]for q in chosen)-int(sum(a[0]=='C'for a in chosen)==d-1)
    return r+2*d+2-d*int(anchor<len(B)),chosen,anchor

def optimal_partial_anchor(d,B,C,u,exterior_bonus=False,physical_widths=None,upper_anchor_ordinal=None):
    """Fixed partial lower ordinals, free anchor role, ordinary labels exclude 2 and L."""
    assert d>=5 and 1<=u<=d-2 and len(C)>=len(B) and len(C)>=2
    assert all(0<=c<=u for c in C)
    eligible=[j for j in range(1,len(C))if C[j]]
    assert eligible
    Z=[]
    if physical_widths is not None:assert len(physical_widths)==len(C) and tuple(min(u,c)for c in physical_widths)==tuple(C)
    # Same width (including upper profile) and B deadline make anchor roles exchangeable.
    for a in {((C[j]if physical_widths is None else physical_widths[j]),j<len(B),B[j]if j<len(B)else 0):j for j in eligible}.values():
      ca=C[a];inside_a=a<len(B)
      for t in range(1,u+1):
        up=0;ord0=upper_anchor_ordinal or t
        if physical_widths is not None:
            up=min(d,max(0,physical_widths[a]-u))
        live=ord0<=up
        g=Flow();src=g.node();dst=g.node();co={};typed=[]
        for key,cap,slots in (('B',d-3,range(1,d-2)),('C',d-3,tuple(k for k in range(1,u+1)if k!=t)),('X',1,())):
            sink=g.node();g.edge(sink,dst,cap,0);dummy=g.node();g.edge(dummy,sink,cap,0);pots=[]
            for k in slots:
                v=g.node();g.edge(v,sink,1,0);pots.append((k,v))
            co[key]=(dummy,pots)
        for j,c in enumerate(C):
            if j==a:continue
            q=g.node();g.edge(src,q,1,0);inside=j<len(B)
            if inside and (b:=B[j]):
                dummy,pots=co['B'];v=b+int(b==d)
                typed.append(g.edge(q,dummy,1,-v,('B',j,None,v)))
                for k,pos in pots:
                    if k<=b:typed.append(g.edge(q,pos,1,-v-b,('B',j,k,v+b)))
                typed.append(g.edge(q,co['X'][0],1,-b,('X',j,None,b)))
            if j and c:
                v=c if inside else 2*c;bonus=c if inside else c-1+int(exterior_bonus);dummy,pots=co['C']
                typed.append(g.edge(q,dummy,1,-v,('C',j,None,v)))
                for k,pos in pots:
                    if k<=c:
                        w=v+bonus+int(max(k,t)<=min(c,ca))+int(live and (upper_anchor_ordinal is not None or k<=up));typed.append(g.edge(q,pos,1,-w,('C',j,k,w)))
        r=g.solve(src,dst);chosen=[v.key for v in typed if not v.cap];assert r==sum(q[-1]for q in chosen)
        base=ca+int(t<=ca)if inside_a else 2*ca+int(exterior_bonus and t<=ca)
        if live:base+=up+(u if upper_anchor_ordinal is not None else min(up,u))+int(physical_widths[a]==2*d)
        Z.append((base+r,chosen,a,t))
    return max(Z,key=lambda v:(v[0],v[2],-v[3]))

def brute(d,B,C,u,eligible):
    # Exhaustive independent check for tiny layouts; enumerate positions by
    # type, then solve the two one-dimensional deadline matches by subsets.
    from E35_staircase_A_cohort_optimality import exact_dp
    def C_dp(T):
        A=[]
        for j in T:
            w=min(u,C[j]);A.append((w,w if j<len(B)else w-1))
        def go(i,used):
            if i==len(A):return 0
            w,t=A[i];return max([go(i+1,used)]+[t+go(i+1,used|1<<j)for j in range(min(w,eligible))if not used>>j&1])
        return sum(w if j<len(B)else 2*w for j,(w,t)in zip(T,A,strict=True))+go(0,0)
    options=[]
    for j,c in enumerate(C):options.append(('-',)+ (('B','X')if j<len(B)and B[j]else())+(('C',)if j and u and c else()))
    r=0
    for V in itertools.product(*options):
        if V.count('X')>1 or V.count('B')>d-2 or V.count('C')>d-3:continue
        cb=[B[j]for j,q in enumerate(V)if q=='B'];wx=sum(B[j]for j,q in enumerate(V)if q=='X')
        r=max(r,exact_dp(cb,d)+wx+C_dp([j for j,t in enumerate(V)if t=='C']))
    return r

def demo():
 from random import Random
 from E35_staircase_A_cohort_optimality import B_schedule
 t0=time.monotonic();rr=Random(62049873);N=400;proof=0;M=None
 for i in range(N):
    d=rr.randrange(5,9);u=rr.randrange(1,d-1);m=rr.randrange(2,7);w=rr.randrange(1,m+1);el=rr.randrange(u+1)
    B=tuple(sorted((rr.randrange(d+1)for _ in range(w)),reverse=True));C=(u,)+tuple(sorted((rr.randrange(u+1)for _ in range(m-1)),reverse=True))
    r,plan=optimal(d,B,C,u,el);q=brute(d,B,C,u,el)
    assert r==q,(d,B,C,u,el,r,q,plan);proof+=1
    # Reference: choose a single C prefix rectangle, pricing B staircases
    # and C's matched regular columns with the same eligible inventory.
    Z=[]
    for s in range(min(d-3,m-1)+1):
        z=min(u,C[s])if s else 0;cb=[b for j,b in enumerate(B)if not 1<=j<=s];v,*_=B_schedule(cb,d);g=0
        for x in range(1,s+1):g+=z if x<len(B)else 2*z
        bonus=sorted((z if x<len(B)else z-1 for x in range(1,s+1)),reverse=True)[:min(el,z)];g+=sum(bonus)
        Z.append(v+g)
    m0=max(Z)
    if M is None or r-m0>M['gain']:
        M=dict(d=d,B=B,C=C,u=u,eligible=el,old=m0,new=r,gain=r-m0,plan=plan)
 J=dict(tiny_exhaustive=proof,best=M,seconds=time.monotonic()-t0,scope='min-cost-flow exact optimum only for weighted B/C placement grammar with fixed slot budgets')
 Path('B-E35-JOINT-DEADLINE-FLOW-PILOT.json').write_text(json.dumps(J,indent=2)+'\n');print(J,flush=True)
if __name__=='__main__':demo()
