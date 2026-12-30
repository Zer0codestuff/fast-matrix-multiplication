#!/usr/bin/env python3
"""Exact independent finite verification of whole-component and uniform scans."""
from bisect import bisect_left, bisect_right
from collections import Counter, deque
from fractions import Fraction
from hashlib import sha256
from heapq import merge
from itertools import combinations_with_replacement
from math import inf
from random import Random
import json

C=Counter()
digest=sha256()
def note(kind, obj):
    C[kind]+=1
    digest.update((kind+":"+repr(obj)+"\n").encode())
def uniqmerge(*lists):
    prev=None
    for z in merge(*lists):
        if z!=prev:
            yield z
        prev=z

class Tariff:
    # ordered piecewise-constant rates on [Q[0],Q[-1]]
    def __init__(self,Q,w):
        self.Q=tuple(Q); self.w=tuple(w); self.W=[0]
        assert len(Q)==len(w)+1 and all(a<b for a,b in zip(Q,Q[1:]))
        assert all(v>=0 for v in w)
        for a,b,z in zip(Q,Q[1:],w):
            self.W.append(self.W[-1]+(b-a)*z)
    def val(self,t):
        i=bisect_right(self.Q,t)-1
        assert 0<=i<len(self.Q)
        return self.W[i]+(t-self.Q[i])*self.w[i] if i<len(self.w) else self.W[-1]
    def sweep(self,ts):
        i=0
        for t in ts:
            assert self.Q[0]<=t<=self.Q[-1]
            while i+1<len(self.Q) and self.Q[i+1]<=t:i+=1
            yield self.W[i]+(t-self.Q[i])*self.w[i] if i<len(self.w) else self.W[-1]

def masks_for(jobs,H):
    return [tuple(((1<<p)-1)<<a for a in range(r,d-p+1)) for r,d,p in jobs]
def independent(jobs,w,C0,penalties=None,gains=None):
    """Enumerate all active masks, not endpoint DP or recursive partitions."""
    H=len(w); M=masks_for(jobs,H); records=[]
    for mask in range(1<<H):
        fit=tuple(any(mask&t==t for t in bank) for bank in M)
        energy=sum(w[i] for i in range(H) if (mask>>i)&1)+C0*(mask&~(mask<<1)).bit_count()
        records.append((fit,energy))
    C["literal_active_masks"]+=len(records)
    C["literal_job_mask_feasibility"]+=len(records)*len(jobs)
    if penalties is not None:
        return min(v+sum(p for p,b in zip(penalties,f) if not b) for f,v in records)
    if gains is not None:
        G=sum(gains); ans=[inf]*(G+1)
        for f,v in records:
            z=sum(p for p,b in zip(gains,f) if not b)
            ans[z]=min(ans[z],v)
        for z in range(1,G+1):ans[z]=min(ans[z-1],ans[z])
        return ans
    return min(v for f,v in records if all(f))

def unit_horizon(jobs,w):
    return Tariff(range(len(w)+1),w)

class Core:
    def __init__(self,jobs,tariff,lam):
        self.jobs=tuple(jobs);self.tar=tariff;self.lam=lam
        self.E=E=sorted(set(r+p for r,d,p in jobs))
        self.S=S=sorted(set(d-p for r,d,p in jobs))
        self.er=[bisect_left(E,r+p)+1 for r,d,p in jobs]
        self.sr=[bisect_left(S,d-p)+1 for r,d,p in jobs]
        self.order=sorted(range(len(jobs)),key=lambda i:(-jobs[i][2],i))
        self.u=len(E);self.v=len(S)
        self.WE=list(tariff.sweep(E))
        self.minimum=min(r for r,d,p in jobs) if jobs else tariff.Q[0]
        self.maximum=max(d for r,d,p in jobs) if jobs else tariff.Q[-1]
    def inside(self,j,x,y):
        return self.er[j]>x and self.sr[j]<=y
    def candidates(self,j):
        E,S,T=self.E,self.S,self.tar
        r,d,P=self.jobs[j]; ec=r+P; sc=d-P
        aseq=[a for a in uniqmerge([self.minimum],S,[e-P for e in E],
                                   T.Q,[c-P for c in T.Q]) if self.minimum<=a<=sc]
        bseq=[max(ec,a+P) for a in aseq]
        YA=XB=QE=0
        for a,b0,wa,wb in zip(aseq,bseq,T.sweep(aseq),T.sweep(bseq)):
            while YA<len(S) and S[YA]<a:YA+=1
            while XB<len(E) and E[XB]<=b0:XB+=1
            while QE<len(E) and E[QE]<b0:QE+=1
            C["literal_candidate_events"]+=1
            assert YA==bisect_left(S,a) and XB==bisect_right(E,b0) and QE==bisect_left(E,b0)
            assert wa==T.val(a) and wb==T.val(b0)
            yield a,b0,YA,XB,QE,wa,wb
    def suffix(self,j,x,y,right):
        # right is a value accessor on an already computed layer (or table)
        E=self.E;ec=self.jobs[j][0]+self.jobs[j][2]
        suf=[(inf,None,None)]*(len(E)+1)
        for pos in range(len(E)-1,-1,-1):
            suf[pos]=suf[pos+1]
            if E[pos]>=ec:
                assert pos+1>x
                t=(self.WE[pos]+right(pos+1,y),E[pos],pos+1)
                if t[0]<suf[pos][0]:suf[pos]=t
                C["literal_suffix_entries"]+=1
        return suf
    def accept(self,j,x,y,left,right,with_plan=False):
        suf=self.suffix(j,x,y,right)
        best=(inf,None)
        for a,b0,ya,xb,qe,wa,wb in self.candidates(j):
            assert ya<y and xb>x
            r=(wb+right(xb,y),b0,xb)
            if suf[qe][0]<r[0]:r=suf[qe]
            cost=self.lam-wa+left(x,ya)+r[0]
            if cost<best[0]:best=(cost,(a,r[1],ya,r[2]))
            if len(self.jobs)<=7 and with_plan:
                # independently test all feasible right events, including b0
                expected=min([wb+right(xb,y)]+
                             [self.tar.val(b)+right(bisect_right(self.E,b),y)
                              for b in self.E if b>=b0])
                assert r[0]==expected
                C["suffix_vs_literal_right_enumeration"]+=1
        return best
    def mandatory(self,validate_states=False):
        u,v=self.u,self.v
        F=[[0]*(v+1) for x in range(u+1)]
        choice={}
        getter=lambda x,y:F[x][y]
        for x in range(u,-1,-1):
            for y in range(v+1):
                j=next((j for j in self.order if self.inside(j,x,y)),None)
                if j is None:continue
                F[x][y],choice[x,y]=self.accept(j,x,y,getter,getter,True)
                C["mandatory_dp_nonempty_cells"]+=1
        def rec(x,y):
            if (x,y) not in choice:return (),{}
            a,b,ya,xb=choice[x,y]
            BL,SL=rec(x,ya)
            BR,SR=rec(xb,y)
            assert set(SL).isdisjoint(SR)
            D={j:max(a,r) for j,(r,d,p) in enumerate(self.jobs)
               if self.inside(j,x,y) and j not in SL and j not in SR}
            assert D
            for j,start in D.items():
                r,d,p=self.jobs[j];assert a<=start and start+p<=b and r<=start<=d-p
            return ((a,b),)+BL+BR,{**SL,**SR,**D}
        blocks,plan=rec(0,v)
        assert len(plan)==len(self.jobs)
        check_plan(self.jobs,self.tar,self.lam,blocks,plan,F[0][v])
        return F[0][v],F,blocks
    def penalty(self,Q):
        u,v=self.u,self.v
        F=[[0]*(v+1) for x in range(u+1)]
        ptr=[]
        for j in reversed(self.order):
            old=F;get=lambda x,y:old[x][y]
            F=[[0]*(v+1) for x in range(u+1)]
            dct={}
            for x in range(u+1):
                for y in range(v+1):
                    if not self.inside(j,x,y):
                        F[x][y]=old[x][y];continue
                    a,opt=self.accept(j,x,y,get,get)
                    r=Q[j]+old[x][y]
                    if r<=a:F[x][y]=r;dct[x,y]=None
                    else:F[x][y]=a;dct[x,y]=opt
                    C["penalty_dp_cells"]+=1
            ptr.append((j,dct))
        ptr.reverse()
        def rec(k,x,y):
            if k==len(ptr):return (),{},set()
            j,dct=ptr[k]
            if (x,y) not in dct:return rec(k+1,x,y)
            ch=dct[x,y]
            if ch is None:
                B,S,R=rec(k+1,x,y)
                return B,S,R|{j}
            a,b,ya,xb=ch
            BL,SL,RL=rec(k+1,x,ya)
            BR,SR,RR=rec(k+1,xb,y)
            central={h:max(a,self.jobs[h][0]) for h in self.order[k:]
                     if self.inside(h,x,y) and h not in SL and h not in SR
                     and h not in RL and h not in RR}
            for h in central:
                r,d,p=self.jobs[h];t=central[h];assert a<=t and t+p<=b and r<=t<=d-p
            assert set(SL).isdisjoint(SR) and RL.isdisjoint(RR)
            return ((a,b),)+BL+BR,{**SL,**SR,**central},RL|RR
        B,S,R=rec(0,0,v)
        assert set(S).isdisjoint(R) and set(S)|R==set(range(len(self.jobs)))
        check_plan(self.jobs,self.tar,self.lam,B,S,F[0][v]-sum(Q[j] for j in R))
        return F[0][v]
    def budget(self,gains):
        u,v=self.u,self.v;G=sum(gains)
        F=[[[0]*(G+1) for y in range(v+1)] for x in range(u+1)]
        ptr=[]
        for j in reversed(self.order):
            old=F;F=[[[0]*(G+1) for y in range(v+1)] for x in range(u+1)]
            dct={}
            for x in range(u+1):
                for y in range(v+1):
                    if not self.inside(j,x,y):
                        F[x][y]=old[x][y][:];continue
                    for z in range(G+1):
                        best=(old[x][y][z-gains[j]],None) if z>=gains[j] else (inf,None)
                        for q in range(z+1):
                            v0,ch=self.accept(j,x,y,lambda a,b:old[a][b][q],
                                              lambda a,b:old[a][b][z-q])
                            if v0<best[0]:best=(v0,(q,ch))
                            C["literal_budget_splits"]+=1
                        assert best[0]<inf
                        F[x][y][z],dct[x,y,z]=best
                        C["budget_dp_cells"]+=1
            ptr.append((j,dct))
        ptr.reverse()
        def rec(k,x,y,z):
            if k==len(ptr):return (),{},set()
            j,dct=ptr[k]
            if (x,y,z) not in dct:return rec(k+1,x,y,z)
            val=dct[x,y,z]
            if val is None:
                B,S,R=rec(k+1,x,y,z-gains[j])
                return B,S,R|{j}
            q,ch=val;a,b,ya,xb=ch
            BL,SL,RL=rec(k+1,x,ya,q)
            BR,SR,RR=rec(k+1,xb,y,z-q)
            assert set(SL).isdisjoint(SR) and RL.isdisjoint(RR)
            D={h:max(a,self.jobs[h][0]) for h in self.order[k:]
               if self.inside(h,x,y) and h not in SL and h not in SR
               and h not in RL and h not in RR}
            for h in D:
                r,d,p=self.jobs[h];t=D[h];assert a<=t and t+p<=b and r<=t<=d-p
            return ((a,b),)+BL+BR,{**SL,**SR,**D},RL|RR
        ans=F[0][v]
        for z in range(G+1):
            B,S,R=rec(0,0,v,z)
            assert set(S).isdisjoint(R) and set(S)|R==set(range(len(self.jobs)))
            assert sum(gains[j] for j in R)<=z
            check_plan(self.jobs,self.tar,self.lam,B,S,ans[z])
            C["budget_output_witnesses"]+=1
        return ans

def check_plan(jobs,tar,lam,blocks,plan,claimed):
    merged=[]
    for a,b in sorted(blocks):
        assert a<=b
        if merged and a<=merged[-1][1]:merged[-1]=(merged[-1][0],max(b,merged[-1][1]))
        else:merged.append((a,b))
    cost=sum(lam+tar.val(b)-tar.val(a) for a,b in merged)
    assert cost==claimed,(jobs,blocks,plan,claimed,cost)
    for j,t in plan.items():
        r,d,p=jobs[j];assert r<=t<=d-p
        assert any(a<=t and t+p<=b for a,b in merged)
        C["actual_uninterrupted_execution_checks"]+=1
    C["actual_merged_block_plan_checks"]+=1

def uniform(jobs,tar,lam):
    if not jobs:return 0
    P=jobs[0][2]
    rep={}; kept=[]; best=None; best_d=inf
    for j in sorted(range(len(jobs)),key=lambda j:(-jobs[j][0],jobs[j][1],j)):
        r,d,p=jobs[j];assert p==P
        if d<best_d:
            best_d=d;best=j;kept.append(j)
        rep[j]=best
    kept.sort(key=lambda i:jobs[i][0])
    E=[jobs[j][0]+P for j in kept];S=[jobs[j][1]-P for j in kept];R=[e-P for e in E]
    assert all(a<b for a,b in zip(E,E[1:])) and all(a<b for a,b in zip(S,S[1:]))
    h=len(E);D=[0];choice=[]
    points=[t for t in uniqmerge(S,tar.Q,[q-P for q in tar.Q]) if R[0]<=t<=S[-1]]
    vals=[g-f for f,g in zip(tar.sweep(points),tar.sweep([t+P for t in points]))]
    leftvals=[g-f for f,g in zip(tar.sweep(R),tar.sweep(E))]
    WS=list(tar.sweep(S)); WE=list(tar.sweep(E))
    longi=0;long=(inf,None);ip=0;ix=0;it=0;Q=deque()
    for j in range(h):
        T=R[j]
        while longi<h and S[longi]<T:
            assert longi<j
            v=D[longi]-WS[longi]
            if v<long[0]:long=(v,longi)
            longi+=1
        while ip<len(points) and points[ip]<=S[j]:
            t=points[ip]
            while S[ix]<t:ix+=1
            assert ix<=j
            assert ix==bisect_left(S,t)
            vh=D[ix]+vals[ip]
            while Q and Q[-1][0]>=vh:Q.pop()
            Q.append((vh,t,ix));ip+=1
            C["uniform_deque_insertions"]+=1
        while Q and Q[0][1]<T:Q.popleft()
        while S[it]<T:it+=1
        assert it<=j and it==bisect_left(S,T)
        cand=(D[it]+leftvals[j],T,it)
        if Q and Q[0][0]<cand[0]:cand=Q[0]
        val,st,i=cand
        # actual linear scan witness of candidate short group
        check=min([D[it]+leftvals[j]]+
                  [D[bisect_left(S,t)]+g for t,g in zip(points[:ip],vals[:ip]) if T<=t])
        assert val==check
        C["uniform_deque_vs_literal_minimum"]+=1
        best=(lam+val,(i,st,st+P))
        if long[1] is not None and lam+WE[j]+long[0]<best[0]:
            i=long[1];best=(lam+WE[j]+long[0],(i,S[i],E[j]))
        D.append(best[0]);choice.append(best[1])
        assert D[-1]>=D[-2]
    blocks=[];plans={}
    end=h-1
    while end>=0:
        i,a,b=choice[end];blocks.append((a,b))
        for t in range(i,end+1):
            j=kept[t];plans[j]=max(a,jobs[j][0])
        end=i-1
    for j in range(len(jobs)):plans[j]=plans[rep[j]]
    check_plan(jobs,tar,lam,blocks,plans,D[-1])
    return D[-1]

def run():
    rng=Random(692021)
    for H in range(1,5):
        universe=[(r,d,p) for r in range(H) for d in range(r+1,H+1) for p in range(1,d-r+1)]
        for n in range(1,4):
            for jobs in combinations_with_replacement(universe,n):
                w=tuple(rng.randrange(4) for _ in range(H));lam=rng.randrange(4)
                core=Core(jobs,unit_horizon(jobs,w),lam)
                val,F,blocks=core.mandatory()
                expected=independent(jobs,w,lam)
                assert val==expected,(jobs,w,lam,val,expected)
                note("mandatory_exhaustive_roots",(jobs,w,lam,val))
                if H<=3:
                    for x in range(core.u+1):
                        for y in range(core.v+1):
                            sub=tuple(jobs[j] for j in range(n) if core.inside(j,x,y))
                            assert F[x][y]==independent(sub,w,lam)
                            C["all_orthant_subproblem_oracles"]+=1
    for H in range(3,10):
        universe=[(r,d,p) for r in range(H) for d in range(r+1,H+1) for p in range(1,d-r+1)]
        for _ in range(120):
            n=rng.randrange(1,8);jobs=tuple(rng.choices(universe,k=n))
            w=tuple(rng.randrange(5) for i in range(H));lam=rng.randrange(7)
            core=Core(jobs,unit_horizon(jobs,w),lam)
            val,F,B=core.mandatory()
            assert val==independent(jobs,w,lam)
            note("mandatory_random_roots",(jobs,w,lam,val))
            if _%8==0:
                mul=Fraction(100000000000003,9999999967);rate=Fraction(43,19);shift=Fraction(-71,11)
                J=tuple((shift+mul*r,shift+mul*d,mul*p) for r,d,p in jobs)
                T=Tariff([shift+mul*t for t in range(H+1)],[rate*v for v in w])
                vv,_,_=Core(J,T,lam*mul*rate).mandatory()
                assert vv==val*mul*rate
                note("rational_shifted_scaled_roots",(J,vv))
        for _ in range(80):
            P=rng.randrange(1,H+1)
            U=[(r,d,P) for r in range(H) for d in range(r+P,H+1)]
            jobs=tuple(rng.choices(U,k=rng.randrange(1,9)))
            w=tuple(rng.randrange(6) for i in range(H));lam=rng.randrange(6)
            T=unit_horizon(jobs,w)
            a=uniform(jobs,T,lam)
            b=independent(jobs,w,lam)
            assert a==b,(jobs,w,lam,a,b)
            note("uniform_tariff_roots",(jobs,w,lam,a))
    for H in range(1,7):
        U=[(r,d,p) for r in range(H) for d in range(r+1,H+1) for p in range(1,d-r+1)]
        for _ in range(25):
            jobs=tuple(rng.choices(U,k=rng.randrange(1,6)))
            w=tuple(rng.randrange(4) for i in range(H));lam=rng.randrange(4)
            core=Core(jobs,unit_horizon(jobs,w),lam)
            costs=tuple(rng.randrange(8) for j in jobs)
            val=core.penalty(costs);ex=independent(jobs,w,lam,penalties=costs)
            assert val==ex,(jobs,w,lam,costs,val,ex)
            note("penalty_roots",(jobs,w,lam,costs,val))
            gains=tuple(rng.randrange(3) for j in jobs)
            val=core.budget(gains);ex=independent(jobs,w,lam,gains=gains)
            assert val==ex,(jobs,w,lam,gains,val,ex)
            note("all_rejection_budget_vectors",(jobs,w,lam,gains,val))
            C["independent_budget_values"]+=len(val)
    # Large actual value-only examples, no wall-time claims or external datasets.
    for n in (16,32,64):
        H=3*n;J=[]
        for k in range(n):
            r=rng.randrange(H);d=rng.randrange(r+1,H+1);p=rng.randrange(1,d-r+1)
            J.append((r,d,p))
        w=tuple(rng.randrange(4) for i in range(H));lam=3
        v,_,_=Core(J,unit_horizon(J,w),lam).mandatory()
        note("large_literal_dp_roots",(tuple(J),w,lam,v))
    return {"scope":"literal exact interval fit, compressed state and physical union; no hardware claim",
            "checks":dict(sorted(C.items())),"total_counted_controls":sum(C.values()),
            "ordered_control_digest":digest.hexdigest()}

if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True,indent=2))
