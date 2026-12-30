"""Finite exact guards for clique bundles, certificates, and physical tapes."""
from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction as F
from itertools import combinations, product
import hashlib, heapq, json, math, random

C = Counter()
def ck(v, label):
    assert v, label
    C[label] += 1

def falling(n,a):
    return math.prod(range(n-a+1,n+1)) if n>=a else 0

def probability_guards():
    # Literal all binary membership words in an ordered sample of all slots.
    for u in range(2,13):
        for b in range(u+1):
            den=math.comb(u,b)
            for a in range(1,min(4,u)+1):
                L=u//a
                total=two=0
                squared=0
                for mark in combinations(range(u),b):
                    S=set(mark)
                    count=sum(all(x in S for x in range(i*a,(i+1)*a))
                              for i in range(L))
                    total+=count
                    squared+=count*count
                    if L>=2:
                        two+=all(x in S for x in range(2*a))
                    ck(count<=L,'literal_bundle_words')
                prob=F(falling(b,a),falling(u,a))
                ex=F(total,den)
                ck(ex==L*prob,'bundle_mean')
                ck(F(squared,den)-ex**2<=L,'bundle_variance')
                if L>=2:
                    joint=F(falling(b,2*a),falling(u,2*a))
                    ck(F(two,den)==joint and joint<=prob**2,'bundle_negative_covariance')
    # Each row represents a full child clique with distinct available colors.
    for p in range(2,9):
        for k in range(2,p+1):
            a=k-1
            for b in range(a,p):
                choices=list(combinations(range(b),a))
                for M in range(1,5 if len(choices)<=12 else 3):
                    for rows in product(choices,repeat=M):
                        hist=Counter(x for row in rows for x in row)
                        ck(sum(hist.values())==a*M and
                           sum(p*t>=M for t in hist.values())>=a,'distinct_heavy_colors')
    # Exact small conditional success martingale: all branching binary histories,
    # conditional probabilities vary with the entire prefix and exceed gamma.
    for h in range(1,10):
        for seed in range(4):
            states=[((),F(1),F(0))]
            second=F(0); first=F(0); failure=F(0); gamma=F(1,4)
            for _ in range(h):
                nxt=[]
                for pref,mass,diff in states:
                    e=F(2+(sum((i+1)*z for i,z in enumerate(pref))+seed+len(pref))%6,8)
                    ck(e>=gamma,'conditional_indicator_probability')
                    nxt.append((pref+(0,),mass*(1-e),diff-e))
                    nxt.append((pref+(1,),mass*e,diff+1-e))
                states=nxt
            for pref,mass,diff in states:
                first+=mass*diff; second+=mass*diff**2
                if 2*sum(pref)<gamma*h:failure+=mass
            ck(first==0 and second<=h,'centered_variance')
            ck(failure<=F(4)/(gamma**2*h),'conditional_failure_bound')

def clock_guards():
    for k in range(2,9):
        for p in range(k,25):
            r=(p-1)//(k-1)
            ck(1<=p-r*(k-1)<=k-1,'palette_residue')
            for q in range(2,10):
                L=[0]+[q**(r-j+1) for j in range(1,r+1)]
                A=[0]+[4*k+j for j in range(1,r+1)]
                T=[0]*(r+1);T[r]=2*k+3
                for j in range(r,0,-1):
                    T[j-1]=A[j]*L[j]*T[j]
                ck(T[0]==T[r]*math.prod(A[1:])*q**(r*(r+1)//2),'population')
                for j in range(1,r+1):
                    ck(T[j-1]%T[j]==0 and T[j]*L[j]>=q*T[j],'direct_epoch_scale')
                    ck((1+(k-1)*L[j])*T[j]<=T[j-1],'disjoint_capacity')
                    if j>1:
                        ck(A[j]*T[j]*L[j-1]==q*T[j-1],'structural_epoch_scale')

@dataclass(eq=False)
class Group:
    level:int
    root:int
    members:set
    birth:int
    uid:int
    core:object=None
    bundles:list=field(default_factory=list)
    match:list=field(default_factory=list)
    good:bool=True
    inherited:frozenset=frozenset()
    structural:object=None
    direct:object=None
    colors:frozenset=frozenset()
    witnesses:dict=field(default_factory=dict)
    losses:dict=field(default_factory=dict)
    assigned:bool=False
    def valid(self):
        return self.level==0 or (self.good and self.structural is None and
                                self.direct is None and self.assigned)
    def reason(self):
        z=[x for x in (self.structural,self.direct) if x is not None]
        return min(z) if z else None

class Tape:
    # Toy scale constants deliberately smaller than the asymptotic constants.
    # No probabilistic success bound is inferred from these experiments.
    def __init__(self,k,p,L,T,seed,policy):
        self.k,self.p,self.L,self.T=k,p,L,T
        self.r=len(L)-1
        self.adj=[set() for _ in range(T[0])]
        self.colors=[i%p for i in range(T[0])]
        self.R=random.Random(seed)
        self.alg=random.Random(9961+policy)
        self.policy=policy
        self.steps=0
        self.banks=[[Group(0,i,{i},0,i) for i in range(T[0])]]+[[] for _ in L[1:]]
        self.uid=T[0];self.edges=[[] for _ in L]
        self.eventcount=0
        self.physical_changes=set()
        self.levelcharges=[set() for _ in L]
        self.structcharges=[{} for _ in L]
        self.events={}
        self.digest=hashlib.sha256()
        self.last=Counter()
    def component(self,v):
        seen={v};todo=[v]
        while todo:
            x=todo.pop()
            for u in self.adj[x]:
                if u not in seen:seen.add(u);todo.append(u)
        return seen
    def repair(self,v):
        S=self.component(v); remain=set(S)
        deg={u:len(self.adj[u]) for u in S}
        heap=[(deg[u],u) for u in S];heapq.heapify(heap);order=[]
        while heap:
            d,x=heapq.heappop(heap)
            if x not in remain or d!=deg[x]:continue
            ck(d<=self.k-1,'literal_degeneracy')
            remain.remove(x);order.append(x)
            for y in self.adj[x]:
                if y in remain:
                    deg[y]-=1
                    heapq.heappush(heap,(deg[y],y))
        col={}
        for x in reversed(order):
            used={col[y] for y in self.adj[x] if y in col}
            choices=[z for z in range(self.p) if z not in used]
            old=self.colors[x]
            if self.policy==0 and old in choices:
                col[x]=old
            elif self.policy==1:
                col[x]=choices[self.alg.randrange(len(choices))]
            else:
                col[x]=choices[(self.steps+x)%len(choices)]
        for x,z in col.items():self.colors[x]=z
    def full_bundles(self,g):
        return [bb for bb in g.match if all(x.valid() for x in bb)]
    def structural_test(self,g):
        if not g.good or g.structural is not None:return
        full=self.full_bundles(g)
        if g.core.valid() and 2*len(full)>=len(g.match):return
        if not g.core.valid():
            reasons=[g.core.reason()]
        else:
            reasons=[x.reason() for B in g.match for x in B if not x.valid()]
        reasons=[x for x in reasons if x is not None]
        ck(bool(reasons),'literal_structural_has_event')
        reason=max(reasons)
        stamp,event=reason
        ck(stamp==self.steps and stamp>g.birth,'new_structural_threshold_event')
        level,charged=self.events[event]
        ck(level<g.level and all(v in g.members for _,v in charged),'descendant_event_identity')
        old=self.structcharges[g.level].setdefault(event,g.uid)
        ck(old==g.uid,'structural_event_unique_per_level')
        g.structural=reason
        C['literal_structural_failures']+=1
    def update(self,u,v,add,level):
        ck(u!=v and (v not in self.adj[u])==add,'physical_edge_operation')
        self.steps+=1
        self.digest.update(f'{u},{v},{int(add)},{level};'.encode())
        old=self.colors.copy()
        if add:
            self.adj[u].add(v);self.adj[v].add(u)
            if self.colors[u]==self.colors[v]:self.repair(u)
        else:
            self.adj[u].remove(v);self.adj[v].remove(u)
        # One policy makes deliberate, valid color changes on deletion and insertion.
        if self.policy==2 and self.steps%17==0:
            z=self.alg.randrange(len(old))
            used={self.colors[x] for x in self.adj[z]}
            opt=[x for x in range(self.p) if x!=self.colors[z] and x not in used]
            if opt:self.colors[z]=opt[0]
        if self.policy==3 and self.steps%19==0:
            self.colors=[(x+1)%self.p for x in self.colors]
        changed={i for i,(a,b) in enumerate(zip(old,self.colors)) if a!=b}
        self.physical_changes.update((self.steps,v) for v in changed)
        C['physical_color_changes']+=len(changed)
        for u,nb in enumerate(self.adj):
            for v in nb:
                if u<v:
                    ck(self.colors[u]!=self.colors[v],'physical_proper_edges')
        for j in range(1,self.r+1):
            for g in self.banks[j]:
                self.structural_test(g)
                if g.assigned and g.direct is None:
                    for b,W in g.witnesses.items():
                        Loss=g.losses[b]
                        for x in W:
                            if x in changed:Loss.setdefault(x,self.steps)
                        if 2*len(Loss)>=len(W):
                            self.eventcount+=1
                            charged={(t,v) for v,t in Loss.items()}
                            ck(charged<=self.physical_changes and
                               charged.isdisjoint(self.levelcharges[j]),'literal_direct_charge_disjoint')
                            self.levelcharges[j]|=charged
                            self.events[self.eventcount]=(j,charged)
                            g.direct=(self.steps,self.eventcount)
                            C['literal_direct_failures']+=1
                            break
                if g.valid():
                    ck(len(g.colors)==j*(self.k-1),'valid_palette_size')
                    for b in g.colors:
                        ck(any(self.colors[x]==b for x in self.adj[g.root]),'actual_blocked_color')
                    ck(self.colors[g.root] not in g.colors,'valid_root_avoidance')
    def form(self,j):
        bank=self.banks[j-1]
        z=1+(self.k-1)*self.L[j]
        perm=self.R.sample(range(len(bank)),self.T[j]*z)
        for a in range(self.T[j]):
            kids=[bank[x] for x in perm[a*z:(a+1)*z]]
            root=kids[0].root
            members=set()
            for child in kids:
                ck(members.isdisjoint(child.members),'disjoint_physical_pieces')
                members|=child.members
            bundles=[kids[i:i+self.k-1] for i in range(1,z,self.k-1)]
            S=kids[0].colors
            matched=[b for b in bundles if all(h.valid() and h.colors==S for h in b)]
            good=kids[0].valid() and len(matched)>=max(1,self.L[j]//4)
            g=Group(j,root,members,self.steps,self.uid,kids[0],bundles,matched,good,S)
            self.uid+=1
            self.banks[j].append(g)
            C['physical_groups']+=1
            C['random_good_groups']+=good
            for bundle in bundles:
                clique=[root]+[x.root for x in bundle]
                for edge in combinations(clique,2):
                    self.edges[j].append(edge)
                    self.update(*edge,True,j)
        self.refresh(j)
    def refresh(self,j):
        self.last[j]+=1
        for g in self.banks[j]:
            g.assigned=False;g.direct=None;g.witnesses={};g.losses={}
            self.structural_test(g)
            if not g.good or g.structural is not None:continue
            full=self.full_bundles(g)
            counts=Counter(self.colors[h.root] for b in full for h in b)
            ck(g.core.valid() and g.core.colors==g.inherited,'fresh_core_certificate')
            ck(all(self.colors[g.root]!=c and c not in g.inherited for c in counts),'fresh_bundle_colors')
            B=sorted(counts,key=lambda c:(-counts[c],c))[:self.k-1]
            ck(len(B)==self.k-1,'fresh_bundle_distinctness')
            w=max(1,len(full)//self.p)
            for b in B:
                W=[h.root for bundle in full for h in bundle if self.colors[h.root]==b][:w]
                ck(len(W)==w and len(set(W))==w,'fresh_literal_witness')
                g.witnesses[b]=W;g.losses[b]={}
            g.colors=g.inherited|frozenset(B);g.assigned=True
            ck(len(g.colors)==j*(self.k-1),'fresh_forbidden_palette')
    def top(self):
        roots=self.R.sample(self.banks[self.r],self.k)
        good=all(x.valid() for x in roots) and len({x.colors for x in roots})==1
        W={(g.root,b):{x for x in self.adj[g.root] if self.colors[x]==b}
           for g in roots for b in g.colors} if good else {}
        start=self.steps
        edges=list(combinations([x.root for x in roots],2))
        for e in edges:self.update(*e,True,self.r+1)
        if good:
            C['actual_common_set_top_attempts']+=1
            S=roots[0].colors
            hits=[g.root for g in roots if self.colors[g.root] in S]
            ck(bool(hits),'actual_top_pigeonhole')
            for v in hits:
                wit=W[v,self.colors[v]]
                ck(bool(wit),'actual_top_witness')
                for x in wit:
                    ck(any((t,x) in self.physical_changes for t in range(start+1,self.steps+1)),
                       'actual_top_neighbor_changes')
        for e in reversed(edges):self.update(*e,False,self.r+1)
    def run(self,H):
        self.form(1)
        for t in range(H):
            due=[j for j in range(1,self.r+1) if t%self.T[j]==0]
            if due:
                j=min(due)
                for z in range(self.r,j,-1):
                    self.banks[z]=[]
                    for e in reversed(self.edges[z]):self.update(*e,False,z)
                    self.edges[z]=[]
                self.refresh(j)
                for z in range(j+1,self.r+1):self.form(z)
            self.top()
        C['physical_updates']+=self.steps
        C['actual_top_attempts']+=H
        for j in range(1,self.r+1):
            ck(self.levelcharges[j]<=self.physical_changes,'level_event_ledger')
            ck(all(x in self.events for x in self.structcharges[j]),'structural_event_ledger')
        ck(sum(map(len,self.levelcharges))<=self.r*len(self.physical_changes),'raw_recolor_multiplicity')
        return self.digest.hexdigest()

def physical_guards():
    for k,p,L,T,H in [
        (2,2,[0,8],[100,8],32),
        (3,4,[0,5],[120,8],32),
        (2,3,[0,9,3],[352,32,4],64),
        (3,5,[0,4,2],[280,28,4],56),
        (2,4,[0,8,4,2],[960,96,16,4],96),
    ]:
        ck((p-1)//(k-1)==len(L)-1,'toy_level_count')
        for seed in range(2):
            digests=[]
            for policy in range(4):
                t=Tape(k,p,L,T,1009+seed,policy)
                digests.append(t.run(H))
            ck(len(set(digests))==1,'literal_oblivious_tape_same_all_policies')
    ck(C['literal_direct_failures']>0 and C['literal_structural_failures']>0 and
       C['actual_common_set_top_attempts']>0,'nonvacuous_coverage')

if __name__=='__main__':
    probability_guards();clock_guards();physical_guards()
    print(json.dumps({'controls':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
