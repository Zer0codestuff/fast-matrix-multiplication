"""Exact finite checks for fixed menus, parity and physical interval ledgers."""
from collections import Counter
from dataclasses import dataclass,field
from fractions import Fraction as F
from itertools import combinations,product
import hashlib,heapq,json,math,random
C=Counter()
def ck(v,name):
    assert v,name
    C[name]+=1

def menu(seq,b):
    l=len(seq)
    U=set().union(*seq)
    if len(U)>=b+3:
        return {i:'automatic' for i in range(10)}
    if len(U)==b+2:
        return {0:'automatic'}
    if len(U)==b+1:
        cuts={i:'automatic' for i in range(1,8)
              if set().union(*seq[:i*l//8])==U==set().union(*seq[i*l//8:])}
        if cuts:return cuts
    out={}
    if len(set(seq[:l//4]))==1:out[8]='homogeneous'
    if len(set(seq[-l//4:]))==1:out[9]='homogeneous'
    return out

def menu_check(seq,b,p):
    options=menu(seq,b)
    ck(bool(options),'universal_menu_nonempty')
    l=len(seq); U=set().union(*seq)
    if len(U)==b+1 and not any(i in options for i in range(1,8)):
        a=max(next(i for i,s in enumerate(seq,1) if z in s) for z in U)
        z=min(max(i for i,s in enumerate(seq,1) if z in s) for z in U)
        ck(l+a-z-1>=7*l//8-2,'first_last_length')
        ck(len(set(seq[:a-1]))<=1 and len(set(seq[z:]))<=1,'literal_homogeneous_ranges')
    for i,typ in options.items():
        if len(U)>=b+3:continue
        if typ=='homogeneous':
            quarter=seq[:l//4] if i==8 else seq[-l//4:]
            ck(len(set(quarter))==1,'actual_homogeneous_config')
        elif i==0:
            for c in set(range(p))-U:
                ck(len(U|{c})>=b+3,'actual_full_color_gain')
        else:
            A=set().union(*seq[:i*l//8]);B=set().union(*seq[i*l//8:])
            ck(A==B==U,'actual_split_union')
            for x in set(range(p))-A:
                for y in set(range(p))-B-{x}:
                    ck(len(U|{x,y})>=b+3,'actual_split_color_gain')
def parity_vectors(v,labels):
    return {tuple((a,b)[(i+o)%2] for i in range(v))+
            tuple((a,b)[(i+t)%2] for i in range(v))
            for a,b in combinations(labels,2) for o in (0,1) for t in (0,1)}
def good_parity(old,v,labels,bridges):
    vec=parity_vectors(v,labels)
    near=[w for w in vec if 8*sum(a!=b for a,b in zip(w,old))<v]
    ck(len(near)<=1,'unique_near_vector')
    if not near:return True
    same=near[0][v-1]==near[0][v]
    return same!=(bridges==1)
def parity_check(old,v,labels):
    vec=parity_vectors(v,labels)
    # Literal existence of bridge colors between exposed endpoints, not parity alone.
    good=0
    for B in (1,2):
        test=good_parity(old,v,labels,B)
        good+=test
        for w in vec:
            used=set(w)
            if len(used)<2:continue
            ext=any(all(a!=b for a,b in zip((w[v-1],)+bridge,
                                            bridge+(w[v],)))
                    for bridge in product(sorted(used),repeat=B))
            ck(ext==((w[v-1]==w[v])==(B==1)),'literal_bridge_extension')
            if test and ext:
                ck(8*sum(a!=b for a,b in zip(old,w))>=v,'literal_old_center_gap')
    ck(good>=1,'fair_parity_success')
def finite_guards():
    R=random.Random(93844)
    for p,b in [(3,1),(4,1),(3,2),(4,3),(5,4)]:
        choices=[frozenset(c) for c in combinations(range(p),b)]
        if len(choices)<=4:
            for seq in product(choices,repeat=8):menu_check(seq,b,p)
        else:
            for _ in range(1000):menu_check(tuple(R.choices(choices,k=8)),b,p)
    for p in range(2,9):
        for b in range(1,p+1):
            choices=[frozenset(c) for c in combinations(range(p),b)]
            for _ in range(80):
                l=64
                if _%3==0:
                    pool=R.sample(choices,min(len(choices),2))
                    a=R.randrange(l+1);seq=(pool[0],)*a+(pool[-1],)*(l-a)
                elif _%3==1:
                    pool=R.sample(choices,min(len(choices),4))
                    seq=tuple(R.choices(pool,k=l))
                else:seq=tuple(R.choices(choices,k=l))
                menu_check(seq,b,p)
    for v in range(4,17):
        labels=tuple(range(4))
        for w in parity_vectors(v,labels):parity_check(w,v,labels)
        for _ in range(100):
            old=[]
            for side in range(2):
                run=[]
                for i in range(v):
                    opt=[z for z in labels if not i or z!=run[-1]]
                    run.append(R.choice(opt))
                old+=run
            parity_check(tuple(old),v,labels)
    # Conditional eligibility itself may depend on the complete prior history.
    for seed in range(5):
        for d in range(1,10):
            states=[((),F(1),F(0))]
            for i in range(d):
                nxt=[]
                for prefix,mass,diff in states:
                    eligible=(sum(prefix)+i+seed)%3!=0
                    e=F(1,2)+F((sum(prefix)+seed)%3,8) if eligible else F(0)
                    ck(e>=F(int(eligible),2),'conditional_parity_mean')
                    nxt.append((prefix+(0,),mass*(1-e),diff-e))
                    nxt.append((prefix+(1,),mass*e,diff+1-e))
                states=nxt
            ck(sum(m*z for _,m,z in states)==0 and
               sum(m*z*z for _,m,z in states)<=d,'conditional_martingale_variance')
    for h in range(1,6):
        for q in range(2,8):
            K=20; A=2
            de=[F(0)]*(h+1);de[h]=F(1,4)
            L=[0]*(h+1);D=[0]*(h+1);T=[0]*(h+1);T[h]=16
            for j in range(h,0,-1):
                L[j]=64*math.ceil(K*q/(64*de[j]))
                D[j]=math.ceil(K*q/de[j])
                de[j-1]=de[j]/(K*A*L[j])
                T[j-1]=A*D[j]*L[j]*T[j]
            D[0]=math.ceil(K*q/de[0])
            for j in range(1,h+1):
                ck(de[j]*D[j]>=K*q and de[j]*L[j]>=K*q,'direct_scale')
                ck(de[j]*D[j-1]>=K*q*L[j],'structural_scale')
                ck(T[j-1]%(D[j]*T[j])==0 and (D[j]*T[j])%T[j]==0,'three_clocks')
                ck(A*L[j]*de[j-1]==de[j]/K,'initial_dirty_scale')
            ck(T[0]*D[0]>=q**(3*2**h-2),'population_exponent_guard')

@dataclass(eq=False)
class Block:
    level:int
    env:tuple
    kids:list
    uid:int
    mods:list=field(default_factory=list)
    leaves:list=field(default_factory=list)
    palette:frozenset=frozenset()
    assigned:bool=False
    inv:object=None
    W:dict=field(default_factory=dict)
    loss:dict=field(default_factory=dict)
    def valid(self):return self.assigned and self.inv is None

@dataclass(eq=False)
class Module:
    env:tuple
    kids:list
    level:int
    uid:int
    cfg:int
    birth:int
    clean:bool
    typ:object
    centers:list=field(default_factory=list)
    path:list=field(default_factory=list)
    res:list=field(default_factory=list)
    bridges:list=field(default_factory=list)
    dead:object=None
    good:bool=False
    ready:bool=False
    fail:object=None
    baseline:tuple=()
    baseline_t:int=0

class Sim:
    # Scaled physical test geometry, not the asymptotic probabilistic constants.
    # All color choices depend only on current intervals plus independent policy RNG.
    def __init__(self,l,D,T,p,seed,policy):
        self.l=l;self.D=D;self.T=T;self.p=p;self.h=len(T)-1
        self.R=random.Random(seed);self.A=random.Random(71310+policy)
        self.policy=policy;self.time=0;self.nextid=0;self.nextmod=0
        self.local_assign=False;self.flip_path=False;self.flip_leaves=False
        self.active={};self.col={};self.hist=set();self.ev=0
        self.input=hashlib.sha256();self.banks=[[] for _ in T]
        self.static=[[] for _ in T];self.levelcharge=[set() for _ in T]
        self.struct_charge=[{} for _ in T]
        # Fixed lower envelopes. Gaps remain wide after every enclosing layer.
        x=0
        for i in range(T[0]):
            env=(x,x+8*D[0]+8)
            self.static[0].append((env,[]))
            x=env[1]+100*(self.h+1)
        for j in range(1,self.h+1):
            z=D[j]*l[j]
            for i in range(T[j]):
                kids=list(range(i*z,(i+1)*z))
                assert max(kids)<T[j-1]
                a=self.static[j-1][kids[0]][0][0]
                b=self.static[j-1][kids[-1]][0][1]
                self.static[j].append(((a-8,b+8),kids))
        self.dummy=(x+1000,x+1002)
    def fresh(self,a,b,j):
        i=self.nextid;self.nextid+=1
        self.update(i,(a,b,j),True)
        return i
    def delete(self,i):
        self.update(i,self.active[i],False)
    def color(self):
        old=self.col;col={};live={};heap=[]
        if self.policy in (4,5):
            # Targeted single-layer fixture keeps the base label fixed and
            # colors the actual overlay paths with two or three labels.
            # The latter is a local non-final module test; not a hard p=4,h=1 instance.
            assert self.h==1
            prev=None
            for i,(x,y,j) in sorted(self.active.items(),key=lambda z:(z[1][0],z[0])):
                if j!=1:col[i]=5 if self.flip_leaves and j==0 else 0;continue
                limit=3 if self.policy==5 else self.p-1
                if prev is None or prev[1]<=x:z=1
                else:z=1+prev[2]%limit
                col[i]=4 if self.flip_path and z==1 else z
                prev=(i,y,z)
        for i,(a,b,j) in sorted(self.active.items(),key=lambda z:(z[1][0],z[1][1],z[0])):
            while heap and heap[0][0]<=a:
                _,u,z=heapq.heappop(heap)
                assert live[z]==u;del live[z]
            ck(len(live)<self.h+1,'physical_halfopen_depth')
            options=[z for z in range(self.p) if z not in live]
            ck(bool(options),'physical_palette_feasible')
            if self.policy in (4,5):
                z=col[i]
                ck(z in options,'targeted_physical_legal_path')
            elif self.policy==0 and old.get(i) in options:
                z=old[i]
            elif self.policy==1:
                z=options[(self.time+i)%len(options)]
            elif self.policy==2:
                z=self.A.choice(options)
            else:
                z=options[0]
            for q in live:ck(z!=q,'physical_proper_overlaps')
            live[z]=i;col[i]=z;heapq.heappush(heap,(b,i,z))
        if self.policy==3 and self.time%23==0:
            col={i:(z+1)%self.p for i,z in col.items()}
        changed={i for i in old.keys()&col.keys() if old[i]!=col[i]}
        self.col=col
        self.hist.update((self.time,i) for i in changed)
        C['physical_surviving_changes']+=len(changed)
        return changed
    def colors_in(self,m):
        a,b=m.env;j=m.level
        return {self.col[i] for i,(x,y,z) in self.active.items()
                if z<=j and a<=x and y<=b}
    def witness(self,m,c):
        a,b=m.env;j=m.level
        return next(i for i,(x,y,z) in self.active.items()
                    if z<=j and a<=x and y<=b and self.col[i]==c)
    def childdeath(self,m):
        if not m.clean or m.dead is not None:return
        bad=[x for x in m.kids if not x.valid()]
        if not bad:return
        q=next(x for x in bad if x.inv is not None)
        ev,t=q.inv
        ck(t>m.birth,'structural_new_child_event')
        prev=self.struct_charge[m.level].setdefault(ev,m.uid)
        ck(prev==m.uid,'structural_child_event_unique')
        m.dead=q.inv;m.ready=False
        C['actual_structural_deaths']+=1
    def fail(self,m):
        ck(m.good and m.typ=='homogeneous' and m.dead is None,'direct_module_eligible')
        if m.fail is not None:return
        diff=[i for i,z in zip(m.path,m.baseline) if self.col[i]!=z]
        v=len(m.path)//2
        ck(8*len(diff)>=v,'actual_hamming_debit')
        for i in diff:
            ck(any((t,i) in self.hist for t in range(m.baseline_t+1,self.time+1)),
               'actual_old_identity_recolored')
        self.ev+=1;m.fail=(self.ev,self.time);m.ready=False
        C['actual_direct_module_failures']+=1
    def invalidate(self,b):
        self.ev+=1;b.inv=(self.ev,self.time)
        C['actual_assigned_block_invalidations']+=1
    def update(self,i,v,insert):
        self.time+=1
        self.input.update(f'{i}:{v}:{int(insert)};'.encode())
        ck((i not in self.active)==insert,'literal_interval_operation')
        if insert:self.active[i]=v
        else:del self.active[i]
        changed=self.color()
        # Bottom-up flags, including during higher initial construction and cleanup.
        for j,bank in enumerate(self.banks):
            for b in bank:
                for m in b.mods:
                    self.childdeath(m)
                    if m.ready and len(self.colors_in(m))<1+3*j:
                        if m.dead is None:self.fail(m)
                        m.ready=False
                if not b.assigned or b.inv is not None:continue
                if j==0:
                    for c,W in b.W.items():
                        for z in W:
                            if z in changed:b.loss[c].add(z)
                        if 2*len(b.loss[c])>=len(W):
                            self.invalidate(b);break
                else:
                    for c,W in b.W.items():
                        for m,z,start in W:
                            if m.uid in b.loss[c]:continue
                            if not m.ready:
                                ck(m.dead is not None or m.fail is not None,'lost_module_event')
                                b.loss[c].add(m.uid)
                            elif c not in self.colors_in(m):
                                ck(z in self.active and self.col[z]!=c and
                                   any((t,z) in self.hist for t in range(start+1,self.time+1)),
                                   'literal_missing_label_change')
                                b.loss[c].add(m.uid)
                        if 2*len(b.loss[c])>=len(W):
                            self.invalidate(b);break
                if b.valid():
                    ck(b.palette<=self.colors_in(b),'valid_real_palette_witness')
    def childcuts(self,kids):
        return [kids[0].env[0]-3]+[(u.env[1]+v.env[0])//2 for u,v in zip(kids,kids[1:])]+[kids[-1].env[1]+3]
    def make_module(self,b,kids):
        self.nextmod+=1;j=b.level
        cfg=self.R.randrange(10);clean=all(x.valid() for x in kids)
        typ=menu(tuple(x.palette for x in kids),1+3*(j-1)).get(cfg) if clean else None
        env=(kids[0].env[0]-5,kids[-1].env[1]+5)
        m=Module(env,kids,j,self.nextmod,cfg,self.time,clean,typ)
        b.mods.append(m)
        cuts=self.childcuts(kids);l=len(kids)
        if cfg==0:
            m.centers.append(self.fresh(cuts[0]-1,cuts[-1]+1,j))
        elif cfg<=7:
            t=cfg*l//8
            for a,z in [(0,t),(t,l)]:
                m.centers.append(self.fresh(cuts[a]-1,cuts[z]+1,j))
        else:
            a=0 if cfg==8 else 3*l//4;v=l//8-1
            q=a+v
            for z in list(range(a,q))+list(range(q+2,q+2+v)):
                id=self.fresh(cuts[z]-1,cuts[z+1]+1,j)
                m.path.append(id);m.centers.append(id)
            m.res=[cuts[q],cuts[q+1],cuts[q+2]]
            ck(len(m.path)==2*v,'physical_two_paths')
        for id in m.centers:
            x,y,z=self.active[id]
            ck(env[0]<=x<y<=env[1],'real_module_envelope')
        C['actual_modules']+=1
        if typ is not None:C['actual_compatible_modules']+=1
    def service(self,j):
        for b in self.banks[j]:
            for m in b.mods:
                m.ready=False;m.good=False;m.fail=None
        for b in self.banks[j]:
            for m in b.mods:
                for id in m.bridges:self.delete(id)
                m.bridges=[]
                if m.cfg>=8:
                    m.baseline=tuple(self.col[i] for i in m.path)
                    m.baseline_t=self.time;B=1+self.R.randrange(2)
                    if m.typ=='homogeneous' and m.dead is None and m.clean:
                        a=0 if m.cfg==8 else 3*len(m.kids)//4
                        S=m.kids[a].palette
                        CK=set(range(self.p))-S
                        m.good=good_parity(m.baseline,len(m.path)//2,sorted(CK),B)
                    a,z,b=m.res
                    for x,y in ([(a,b)] if B==1 else [(a,z),(z,b)]):
                        m.bridges.append(self.fresh(x-1,y+1,j))
                if not m.clean or m.dead is not None or m.typ is None:continue
                if m.typ=='automatic':
                    ck(len(self.colors_in(m))>=1+3*j,'literal_automatic_gain')
                    m.ready=True
                elif m.good:
                    if len(self.colors_in(m))>=1+3*j:m.ready=True
                    else:self.fail(m)
                if m.ready: C['actual_ready_modules']+=1
    def refresh(self,j):
        # Higher banks have already been retired. Reset only this metadata.
        for b in self.banks[j]:
            b.assigned=False;b.inv=None;b.W={};b.loss={}
            if j==0:
                g=Counter(self.col[i] for i in b.leaves)
                c=min(g,key=lambda z:(-g[z],z))
                b.palette=frozenset({c})
                b.W={c:[i for i in b.leaves if self.col[i]==c][:max(1,len(b.leaves)//self.p)]}
                b.loss={c:set()};b.assigned=True
            elif j<self.h or self.local_assign:
                ready=[m for m in b.mods if m.ready]
                if not ready:continue
                cnt=Counter(c for m in ready for c in self.colors_in(m))
                P=sorted(cnt,key=lambda c:(-cnt[c],c))[:1+3*j]
                ck(len(P)==1+3*j,'literal_ready_palette_cardinality')
                for c in P:
                    W=[(m,self.witness(m,c),self.time) for m in ready if c in self.colors_in(m)]
                    b.W[c]=W[:max(1,len(ready)//self.p)];b.loss[c]=set()
                    ck(bool(b.W[c]),'literal_ready_witness_module')
                b.palette=frozenset(P);b.assigned=True
    def form(self,j):
        if j==0:
            for uid,(env,k) in enumerate(self.static[0]):
                b=Block(0,env,[],uid);self.banks[0].append(b)
                for z in range(self.D[0]):
                    x=env[0]+4+8*z
                    b.leaves.append(self.fresh(x,x+2,0))
            self.refresh(0);return
        for uid,(env,ix) in enumerate(self.static[j]):
            kids=[self.banks[j-1][x] for x in ix]
            b=Block(j,env,kids,uid);self.banks[j].append(b)
            for s in range(0,len(kids),self.l[j]):
                self.make_module(b,kids[s:s+self.l[j]])
        self.service(j);self.refresh(j)
    def retire(self,j):
        old=self.banks[j];self.banks[j]=[]
        for b in old:
            for m in b.mods:
                for z in m.bridges+m.centers:self.delete(z)
    def run(self,H):
        self.form(0)
        for t in range(H):
            due=[j for j in range(self.h+1) if t%self.T[j]==0]
            if due:
                j=min(due)
                for z in range(self.h,j,-1):self.retire(z)
                # Retire retained palette before a scheduled geometry service.
                for b in self.banks[j]:b.assigned=False;b.W={};b.loss={}
                if j and t%(self.D[j]*self.T[j])==0:self.service(j)
                self.refresh(j)
                for z in range(j+1,self.h+1):self.form(z)
            id=self.fresh(*self.dummy,self.h+1);self.delete(id)
        C['literal_interval_updates']+=self.time
        return self.input.hexdigest()

def physical_guards():
    # Scaled small hierarchy; exact geometry and event dependencies are tested,
    # asymptotic constants and probabilistic tail bounds are checked separately.
    for l,D,T,p,H in [
        ([0,64],[2,2],[128,1],3,6),
        ([0,16,16],[2,2,1],[512,16,1],4,20),
    ]:
        for seed in range(2):
            digests=[]
            for policy in range(4):
                s=Sim(l,D,T,p,66291+seed,policy);digests.append(s.run(H))
            ck(len(set(digests))==1,'actual_oblivious_same_tape')
    for p in (3,4):
        t=Sim([0,64],[2,2],[128,1],p,66291,4)
        t.run(12)
    # Local non-final block test (p=6): a compatible homogeneous path
    # keeps 4 colors, loses one chosen label to an actual surviving recolor,
    # then loses readiness when the fixed lower base label is changed.
    t=Sim([0,64],[2,2],[128,1],6,66291,5)
    t.local_assign=True;t.form(0);t.form(1)
    ck(any(b.valid() for b in t.banks[1]),'targeted_assigned_inner_palette')
    t.flip_path=True
    z=t.fresh(*t.dummy,2);t.delete(z)
    t.refresh(1)
    ck(any(b.valid() for b in t.banks[1]),'targeted_reassigned_inner_palette')
    t.flip_leaves=True
    z=t.fresh(*t.dummy,2);t.delete(z)
    C['literal_interval_updates']+=t.time
    ck(C['actual_ready_modules']>0 and C['actual_assigned_block_invalidations']>0
       and C['actual_structural_deaths']>0 and C['actual_direct_module_failures']>0
       and C['literal_missing_label_change']>0 and C['lost_module_event']>0,
       'nonvacuous_physical_coverage')

if __name__=='__main__':
    finite_guards();physical_guards()
    print(json.dumps({'controls':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
