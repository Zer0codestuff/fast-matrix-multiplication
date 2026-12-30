#!/usr/bin/env python3
"""Exact finite controls: literal graph updates, color-state and certificate ledgers."""
from collections import Counter, defaultdict
from itertools import combinations, permutations
import math
import random
import json

C=Counter()
rng=random.Random(301220261140)
def check(name, cond):
    assert cond, name
    C[name]+=1

def param_guards():
    for k in range(2,9):
        for p in range(k,min(4*k+1,25)):
            r,s=divmod(p,k)
            A=16*k*p*2**p
            for q in (4,7,16,63):
                T={r:A*q}
                for j in range(r-1,0,-1):T[j]=A*q*T[j+1]
                for j in range(2,r+1):
                    b=(j-1)*k
                    check('exact_pigeonhole_child_budget',3*T[j-1]>=4*(2**p)*k*b*q*T[j])
                    check('exact_suffix_geometric_size',sum(T[l] for l in range(j,r+1))<=2*T[j])
                check('exact_top_remainder_reservations',3*T[r]>=4*(2**p)*(s+1)*(r*k)*q)
                check('exact_population_exponent',T[1]==A**r*q**r)

def certificate_guards():
    for k in (2,3,4):
        for j in (2,3):
            b=(j-1)*k
            for p in (j*k,j*k+1):
                S=set(range(b))
                # All palette subsets and proper center choices for modest
                # sizes; for larger cases, literal deterministic sampling.
                subs=[set(x) for h in range(k,j*k) for x in combinations(range(p),h)]
                if len(subs)>180:subs=rng.sample(subs,180)
                for F in subs:
                    choices=list(permutations(sorted(F),k))
                    if len(choices)>120:choices=rng.sample(choices,120)
                    for cc in choices:
                        for q in (1,2,7):
                            losses=q*sum(l not in F or l==c for c in cc for l in S)
                            check('exact_minimum_literal_rep_losses',losses>=q)
    for k in range(2,8):
        for r in range(1,5):
            for s in range(k):
                p=r*k+s;S=set(range(r*k))
                if math.perm(p,s+1)<=2000:cc=list(permutations(range(p),s+1))
                else:cc=[tuple(rng.sample(range(p),s+1)) for _ in range(2000)]
                for labels in cc:
                    check('exact_residual_clique_obstruction',any(l in S for l in labels))

class Graph:
    def __init__(self,k,p):
        self.k=k;self.p=p;self.g={};self.gid={};self.groups=defaultdict(set)
        self.color={};self.idx=0;self.tick=0
        self.last={};self.cost=0
    def add(self,gid,neighbors,want,force=False):
        v=self.idx;self.idx+=1
        self.tick+=1;old=dict(self.color)
        nbr=set(neighbors)
        check('literal_neighbor_existence',nbr<=self.g.keys())
        check('literal_clique_birth',self.groups[gid]<=nbr and len(self.groups[gid])<self.k)
        self.g[v]=nbr;self.gid[v]=gid;self.groups[gid].add(v)
        for u in nbr:self.g[u].add(v)
        forbidden={self.color[u] for u in nbr}
        options=set(range(self.p))-forbidden
        if force or not options:
            self.canonical_component(v)
        else:self.color[v]=want if want in options else min(options)
        self.record(old)
        return v
    def delete(self,v):
        self.tick+=1;old=dict(self.color)
        for u in self.g[v]:self.g[u].remove(v)
        self.groups[self.gid[v]].remove(v)
        del self.g[v],self.gid[v],self.color[v]
        self.record(old)
    def canonical_component(self,v):
        # The quotient of the actual clique groups by their bridge edges
        # is a forest. Color the reached component with k colors.
        start=self.gid[v];seen={start};todo=[(start,None,None)]
        while todo:
            group,endpoint,avoid=todo.pop()
            verts=sorted(self.groups[group]);assert verts
            if endpoint is None:
                for z,lab in zip(verts,range(self.k)):self.color[z]=lab
            else:
                lab=next(x for x in range(self.k) if x!=avoid)
                self.color[endpoint]=lab
                for z,t in zip((z for z in verts if z!=endpoint),(t for t in range(self.k) if t!=lab)):self.color[z]=t
            for z in verts:
                for u in self.g[z]:
                    h=self.gid[u]
                    if h not in seen:
                        seen.add(h);todo.append((h,u,self.color[z]))
    def record(self,old):
        for v in old.keys()&self.color.keys():
            if old[v]!=self.color[v]:
                self.last[v]=self.tick;self.cost+=1;C['literal_paid_recolors']+=1
        check('literal_all_vertices_colored',self.color.keys()==self.g.keys())
        for v,n in self.g.items():
            check('literal_vertex_palette',0<=self.color[v]<self.p)
            for u in n:
                if v<u:check('literal_proper_graph_edge',self.color[v]!=self.color[u])
        C['literal_graph_updates']+=1
    def geometry(self):
        # Verify actual group cliques and bridge quotient acyclicity.
        groups={i:s for i,s in self.groups.items() if s}
        for gid,vs in groups.items():
            check('literal_clique_group_size',len(vs)<=self.k)
            for v in vs:check('literal_complete_clique_group',self.g[v]&vs==vs-{v})
        links=set()
        parent={gid:gid for gid in groups}
        def find(x):
            while parent[x]!=x:x=parent[x]
            return x
        for v,n in self.g.items():
            for u in n:
                if u<v and self.gid[u]!=self.gid[v]:
                    a,b=self.gid[u],self.gid[v];key=tuple(sorted((a,b)))
                    check('literal_unique_intergroup_bridge',key not in links);links.add(key)
                    x,y=find(a),find(b);check('literal_bridge_quotient_forest',x!=y);parent[x]=y
    def labels(self,vs):
        check('literal_live_block_members',vs<=self.g.keys())
        return {self.color[v] for v in vs}

class Experiment:
    def __init__(self,k,p,q,Tr,frequency):
        self.k=k;self.p=p;self.r=p//k;self.s=p%k;self.q=q
        self.T={self.r:Tr}
        # Smaller banks for the literal simulation: the policy only uses the
        # canonical initial slices in valid blocks, so a common palette is
        # abundant. Universal large-palette constants tested separately.
        A=2*k*p*q
        for j in range(self.r-1,0,-1):self.T[j]=A*self.T[j+1]
        self.G=Graph(k,p);self.bank={};self.centers=defaultdict(set)
        self.top=set();self.gen=0;self.gid=0;self.charges=defaultdict(set)
        self.invalids=Counter();self.reset_ids=set();self.reset_mass=0;self.F=0
        self.freq=frequency;self.constructed=0
        base=[]
        for _ in range(self.T[1]):
            group=self.nextgid();vs=set()
            for color in range(k):
                v=self.G.add(group,vs,color);vs.add(v)
            base.append({'members':vs,'complete':True,'bad':False})
        self.bank[1]={'blocks':base,'gen':-1}
        self.base_updates=self.G.tick
    def nextgid(self):
        self.gid+=1;return self.gid
    def prepare(self,j,count,num,b):
        lower=self.bank[j];groups=defaultdict(list)
        for B in lower['blocks']:
            if not B['complete'] or B['bad']:continue
            labs=self.G.labels(B['members'])
            assert len(labs)>=b
            S=tuple(sorted(labs)[:b]);groups[S].append(B)
        S,children=max(groups.items(),key=lambda z:(len(z[1]),z[0]))
        need=count*num*b*self.q
        check('literal_selection_enough_common_blocks',len(children)>=need)
        plans=[];at=0;time=self.G.tick
        for _ in range(count):
            centers=[];members=set()
            for i in range(num):
                reps=[]
                for l in S:
                    for _ in range(self.q):
                        B=children[at];at+=1
                        check('literal_disjoint_child_collection',not (members&B['members']))
                        members|=B['members']
                        v=min(v for v in B['members'] if self.G.color[v]==l)
                        reps.append((v,l))
                centers.append(reps)
            plans.append({'members':members,'reps':centers,'selected':time,'S':S,'bad':False,'complete':False,'centers':[]})
        check('literal_selection_cardinality',at==need)
        allreps=[v for plan in plans for rep in plan['reps'] for v,l in rep]
        check('literal_distinct_bank_representatives',len(allreps)==len(set(allreps)))
        return plans
    def scan(self):
        triggers=[]
        for j,bank in sorted(self.bank.items()):
            if j==1:continue
            for B in bank['blocks']:
                if not B['complete'] or B['bad']:continue
                labs=self.G.labels(B['members'])
                if len(labs)<j*self.k:
                    B['bad']=True;self.invalids[j]+=1
                    reprs=[(v,l) for rep in B['reps'] for v,l in rep]
                    check('literal_certificate_rep_alive',all(v in self.G.g for v,l in reprs))
                    lost=[v for v,l in reprs if self.G.color[v]!=l]
                    check('literal_invalid_bank_rep_losses',len(lost)>=self.q)
                    for v in lost[:self.q]:
                        event=(self.G.last[v],v)
                        check('literal_rep_change_after_selection',event[0]>B['selected'])
                        check('literal_nonrepeated_level_charge',event not in self.charges[j])
                        self.charges[j].add(event)
                    C['literal_actual_block_invalidations']+=1
            invalid=sum(B['bad'] for B in bank['blocks'])
            if 4*invalid>=self.T[j]:triggers.append(j)
        check('literal_bank_total_charge',self.q*sum(self.invalids.values())==sum(map(len,self.charges.values()))<=(self.r-1)*self.G.cost)
        return min(triggers,default=None)
    def episode(self,start):
        # Disable before erasing any representative identity.
        for j in list(self.bank):
            if j>=start:del self.bank[j]
        for v in list(sorted(self.top,reverse=True)):
            self.top.remove(v);self.G.delete(v);yield
        for j in range(self.r,start-1,-1):
            for v in list(sorted(self.centers[j],reverse=True)):
                self.centers[j].remove(v);self.G.delete(v);yield
        for j in range(start,self.r+1):
            plans=self.prepare(j-1,self.T[j],self.k,(j-1)*self.k)
            self.gen+=1;self.bank[j]={'gen':self.gen,'blocks':plans}
            for B in plans:
                group=self.nextgid();oldcenters=set()
                for ci,rep in enumerate(B['reps']):
                    want=(j-1)*self.k+ci
                    v=self.G.add(group,oldcenters|{v for v,l in rep},want,force=self.freq>0 and (self.G.tick+1)%self.freq==0)
                    B['centers'].append(v);B['members'].add(v);oldcenters.add(v);self.centers[j].add(v)
                    if ci==self.k-1:B['complete']=True;self.constructed+=1
                    yield
    def top_episode(self):
        B=self.prepare(self.r,1,self.s+1,self.r*self.k)[0]
        group=self.nextgid();top=[]
        for ci,rep in enumerate(B['reps']):
            v=self.G.add(group,set(top)|{v for v,l in rep},self.r*self.k+ci)
            top.append(v);self.top.add(v)
            if ci==self.s:
                lost=[v for rep in B['reps'] for v,l in rep if self.G.color[v]!=l]
                check('literal_completed_top_rep_losses',len(lost)>=self.q)
                check('literal_top_rep_change_window',all(self.G.last[v]>B['selected'] for v in lost))
                self.F+=1
                C['literal_actual_completed_top_attempts']+=1
            yield
        for v in reversed(top):
            self.G.delete(v);self.top.remove(v);yield
    def run(self,steps):
        if self.r==1:
            gen=self.top_episode();kind='top';start=self.G.tick;level=0
        else:
            gen=self.episode(2);kind='bank';start=self.G.tick;level=2
        planned_initial=2*self.k*sum(self.T.values())+self.k
        def close():
            dt=self.G.tick-start
            if kind=='top':check('literal_top_operation_budget',dt<=2*self.k)
            else:check('literal_suffix_operation_budget',dt<=2*self.k*sum(self.T[j] for j in range(level,self.r+1))+self.k)
        for it in range(steps):
            try:next(gen)
            except StopIteration:
                close()
                gen=self.top_episode();kind='top';start=self.G.tick;level=0
                next(gen)
            if it%37==0:self.G.geometry()
            trigger=self.scan()
            if trigger is not None:
                bank=self.bank[trigger];gid=bank['gen']
                check('literal_trigger_generation_unique',gid not in self.reset_ids);self.reset_ids.add(gid)
                check('literal_threshold_certificate_count',4*sum(B['bad'] for B in bank['blocks'])>=self.T[trigger])
                close()
                self.reset_mass+=self.T[trigger]
                C['literal_actual_resets']+=1
                if kind=='bank':C['literal_interrupted_suffix_episodes']+=1
                else:C['literal_interrupted_top_episodes']+=1
                gen=self.episode(trigger);kind='bank';start=self.G.tick;level=trigger
            check('literal_reset_event_budget',self.reset_mass<=4*sum(self.invalids.values()))
            check('literal_combined_recourses',self.q*(self.F+sum(self.invalids.values()))<=self.r*self.G.cost)
            check('literal_population_account',len(self.G.g)<=self.k*sum(self.T.values())+self.k)
        close();self.G.geometry()

def physical_controller():
    # r=1 covers odd residual clique, larger r checks actual bank resets.
    for k,p,q,Tr,frequency,steps in [
        (2,2,2,20,0,120),(2,3,2,24,0,120),
        (3,3,1,16,0,130),(3,5,1,24,0,150),
        (2,4,1,12,0,250),(2,5,1,16,0,260),
        (2,4,1,12,7,230),(2,5,1,16,11,220),
        (2,6,1,8,13,300),
        (3,6,1,10,9,180),
    ]:
        Experiment(k,p,q,Tr,frequency).run(steps)

def bucket_fixtures():
    for k in (2,3,4):
        for r in (1,2,3,4):
            for rep in range(8):
                N=rng.randint(10,38);B=1
                while B**r<N+1:B+=1
                live={};edges=set();bucket={};col={}
                t=0;U=0;charged=0;actual=0;idx=0
                for _ in range(320):
                    old=dict(col);oldids=set(live);move=None
                    choice=rng.randrange(4)
                    if live and (len(live)==N or choice==1):
                        v=rng.choice(list(live));del live[v],bucket[v],col[v]
                        edges={e for e in edges if v not in e}
                    elif choice==2 and len(live)>=2:
                        u,v=rng.sample(list(live),2);e=tuple(sorted((u,v)))
                        if e in edges:edges.remove(e)
                        elif live[u]!=live[v]:edges.add(e);move=v
                    else:
                        v=idx;idx+=1;live[v]=rng.randrange(k);move=v
                        for u,c in live.items():
                            if u!=v and c!=live[v] and rng.randrange(4)==0:edges.add(tuple(sorted((u,v))))
                    if move is not None:
                        U+=1;t+=1
                        if move in bucket:del bucket[move]
                        if r==1 or t==B**(r-1):
                            affected=list(live);j=r-1;t=0
                            C['actual_full_bucket_resets']+=1
                        else:
                            j=0
                            while t%(B**(j+1))==0:j+=1
                            assert j<r-1
                            affected=[move]+[v for v,b in bucket.items() if b<=j]
                            check('literal_digit_bucket_capacity',len(affected)<=B**(j+1))
                        for v in affected:bucket[v]=j;col[v]=j*k+live[v]
                        charged+=len(affected)
                    actual+=sum(old[v]!=col[v] for v in oldids&live.keys())
                    check('literal_bucket_color_coverage',col.keys()==live.keys()==bucket.keys())
                    check('literal_bucket_palette',all(0<=c<k*r for c in col.values()))
                    for u,v in edges:check('literal_bucket_proper_graph_edge',col[u]!=col[v])
                    check('literal_bucket_actual_charge_bound',actual<=charged<=r*B*U)
                    C['literal_mixed_bucket_updates']+=1

if __name__=='__main__':
    param_guards()
    certificate_guards()
    physical_controller()
    bucket_fixtures()
    print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
