from collections import Counter
from itertools import permutations, product, combinations
import random,json,math

C=Counter()
def ck(key,x): assert x,key; C[key]+=1

B=8
class Node:
    def __init__(self,t,level,lo,hi,keys=None,children=None):
        self.t=t; self.uid=t.next; t.next+=1
        self.level=level;self.lo=lo;self.hi=hi
        self.keys=[] if keys is None else list(keys);self.children=[] if children is None else list(children)
        self.refresh()
        self.birth=self.w
        t.life[self.uid]=[self.w,self.w,0]
        self.rel={}; self.ids=[];self.actual=None
    def refresh(self):
        self.w=len(self.keys) if self.level==0 else sum(x.w for x in self.children)
        if self.uid in self.t.life:
            self.t.life[self.uid][1]=max(self.t.life[self.uid][1],self.w)
    def cuts(self):
        return [self.lo]+[x.hi for x in self.children[:-1]]+[self.hi]
    def insert(self,key):
        if not self.level:
            self.keys=sorted(self.keys+[key])
        else:
            i=next(i for i,c in enumerate(self.children) if c.hi is None or key<=c.hi)
            old=self.children[i]
            z=old.insert(key)
            self.children[i:i+1]=z
        self.refresh()
        if self.w<=B**self.level: return [self]
        ck('exact_overflow',self.w==B**self.level+1)
        self.t.life[self.uid][2]=1
        if not self.level:
            cut=self.keys[0]
            a=Node(self.t,0,self.lo,cut,keys=self.keys[:1])
            b=Node(self.t,0,cut,self.hi,keys=self.keys[1:])
        else:
            ck('postbirth_insertion_credit',4*(self.w-self.birth)>=B**self.level)
            p=min(range(1,len(self.children)),key=lambda i:abs(2*sum(c.w for c in self.children[:i])-self.w))
            cut=self.children[p-1].hi
            a=Node(self.t,self.level,self.lo,cut,children=self.children[:p])
            b=Node(self.t,self.level,cut,self.hi,children=self.children[p:])
            ck('retained_child_objects',all(x is y for x,y in zip(a.children+b.children,self.children)))
            ck('split_lower_upper_weight',all(B**self.level<=4*v.w<=3*B**self.level for v in (a,b)))
        ck('split_conservation',a.w+b.w==self.w)
        C['literal_split_nodes']+=1
        return [a,b]
    def allkeys(self):
        if not self.level:return self.keys
        return sum([c.allkeys() for c in self.children],[])
    def nodes(self):
        yield self
        for c in self.children:yield from c.nodes()
    def shape(self):
        ck('valid_capacity',self.w<=B**self.level)
        if self.level:
            ck('constant_fanout',2<=len(self.children)<=4*B)
            ck('sibling_bounds',self.children[0].lo==self.lo and self.children[-1].hi==self.hi and all(x.hi==y.lo for x,y in zip(self.children,self.children[1:])))
            ck('child_levels',all(x.level+1==self.level for x in self.children))
            for x in self.children:
                if x.level:ck('nonroot_minweight',4*x.w>=B**x.level)
                x.shape()
        else:ck('leaf_at_most_one',len(self.keys)<=1)

class Tree:
    def __init__(self):
        self.next=0;self.life={};self.root=Node(self,0,None,None)
    def insert(self,key):
        rs=self.root.insert(key)
        if len(rs)==2:self.root=Node(self,rs[0].level+1,None,None,children=rs)
        else:self.root=rs[0]
        self.root.shape()

def active(intervals,cut):
    if cut is None:return ()
    return tuple(i for i,(l,r) in sorted(intervals.items()) if l<=cut<r)

def assignments(ids,k):
    return permutations(range(k),len(ids))
def compat(i,a,j,b):
    d=dict(zip(i,a))
    return all(x not in d or d[x]==y for x,y in zip(j,b))
def orbit(ids,cols):
    mp={}; out=[]
    for c in cols[0]+cols[1]:
        if c not in mp:mp[c]=len(mp)
        out.append(mp[c])
    return tuple(out)

def table(v,intervals,k,brute=False):
    for c in v.children:table(c,intervals,k,brute)
    v.ids=[active(intervals,c) for c in v.cuts()]
    ck('clique_capacity',all(len(a)<=k for a in v.ids))
    v.rel={}
    if not v.children:
        for a,b in product(assignments(v.ids[0],k),assignments(v.ids[-1],k)):
            if compat(v.ids[0],a,v.ids[-1],b):v.rel[(a,b)]=(a,b)
    else:
        for start in assignments(v.ids[0],k):
            paths={start:(start,)}
            for i,c in enumerate(v.children):
                ck('consistent_child_cut_ids',c.ids[0]==v.ids[i] and c.ids[-1]==v.ids[i+1])
                nex={}
                for (a,b) in c.rel:
                    if a in paths and b not in nex:nex[b]=paths[a]+(b,)
                paths=nex
            for b,p in paths.items():v.rel[(start,b)]=p
    ck('exact_orbit_cardinal_bound',len({orbit(v.ids,(a,b)) for a,b in v.rel})<=math.factorial(k))
    for (a,b),p in v.rel.items():
        ck('literal_feasible_witness',p[0]==a and p[-1]==b and (all((p[i],p[i+1]) in c.rel for i,c in enumerate(v.children)) if v.children else compat(v.ids[0],a,v.ids[-1],b)))
    if brute:
        cuts=[v.lo]+v.allkeys()+[v.hi]
        ss=[active(intervals,c) for c in cuts]
        relevant=sorted(set(x for row in ss for x in row))
        if len(relevant)<=7:
            exact=set()
            for color in product(range(k),repeat=len(relevant)):
                f=dict(zip(relevant,color))
                if all(len({f[x] for x in a})==len(a) for a in ss):
                    exact.add((tuple(f[x] for x in v.ids[0]),tuple(f[x] for x in v.ids[-1])))
            ck('independent_full_semantic_relation',exact==v.rel.keys())
            C['brute_colorings_enumerated']+=k**len(relevant)

def paint(v,outer,colors,old,full,charged,old_rel):
    oldrow,oldids=old.get(v.uid,(None,None))
    ok=False
    if oldrow is not None and oldids==v.ids and oldrow[0]==outer[0] and oldrow[-1]==outer[1]:
        ok=(all((oldrow[i],oldrow[i+1]) in c.rel for i,c in enumerate(v.children)) if v.children else outer in v.rel)
    ck('prescribed_pair_feasible',outer in v.rel)
    if full or not ok:
        if not full:
            charged.append(v.w+1)
            C['literal_independent_rebuild']+=1
            if oldids==v.ids and oldrow is not None and oldrow[0]==outer[0] and oldrow[-1]==outer[1] and v.children:
                ck('actual_tuple_lost_child',any((oldrow[i],oldrow[i+1]) not in c.rel and (oldrow[i],oldrow[i+1]) in old_rel[c.uid][1] for i,c in enumerate(v.children)))
        p=v.rel[outer]; full=True
    else:p=oldrow
    ext=set(v.ids[0])|set(v.ids[-1])
    changes={}
    for ids,row in zip(v.ids,p):
        for x,c in zip(ids,row):
            ck('equal_identity_across_cuts',x not in changes or changes[x]==c)
            changes[x]=c
    for x,c in changes.items():
        if x not in ext:colors[x]=c
        else:ck('fixed_outer_record_color',colors[x]==c)
    v.actual=p
    for i,c in enumerate(v.children):
        paint(c,(p[i],p[i+1]),colors,old,full,charged,old_rel)

def run(interval_order,brute):
    t=Tree(); seen={};colors={};k=0
    total=0; debit=0
    for i,(l,r) in enumerate(interval_order):
        start=(l,1,i);end=(r,0,i)
        ck('nonempty_interval',start<end)
        # Raw new events are inserted before the interval is activated; exact
        # table computation from the previous geometry initializes all new cuts.
        t.insert(start); t.insert(end)
        table(t.root,seen,max(1,k),brute)
        old={v.uid:(tuple(tuple(colors[x] for x in a) for a in v.ids),list(v.ids)) for v in t.root.nodes()}
        old_rel={v.uid:((v.ids[0],v.ids[-1]),set(v.rel)) for v in t.root.nodes()}
        for v in t.root.nodes():ck('old_display_kept_through_splits',(old[v.uid][0][0],old[v.uid][0][-1]) in v.rel)
        seen[i]=(start,end)
        maxd=max(len(active(seen,key)) for key in t.root.allkeys())
        prev=colors.copy()
        changed=(maxd!=k); k=maxd
        table(t.root,seen,k,brute)
        if not changed:
            for v in t.root.nodes():
                b,rel=old_rel[v.uid]
                if b==(v.ids[0],v.ids[-1]):
                    ck('semantic_relation_monotone',set(v.rel)<=rel)
                    oldor={orbit(v.ids,x) for x in rel}
                    newor={orbit(v.ids,x) for x in v.rel}
                    ck('orbit_set_monotone',newor<=oldor)
                    C['actual_orbits_lost']+=len(oldor-newor)
        ch=[]
        paint(t.root,((),()),colors,old if not changed else {},False,ch,old_rel)
        ck('all_records_explicit',set(colors)==set(seen))
        ck('number_of_colors_optimal',len(set(colors.values()))==k)
        for u,v in combinations(seen,2):
            a,b=seen[u];c,d=seen[v]
            ck('literal_overlap_coloring',not(a<d and c<b) or colors[u]!=colors[v])
        changed_count=sum(colors[x]!=c for x,c in prev.items())
        ck('actual_recourse_charged',changed_count<=sum(ch))
        total+=changed_count;debit+=sum(ch)
        ck('all_events_retained',t.root.allkeys()==sorted(x for pair in seen.values() for x in pair))
    n=len(seen)
    mass=sum(1+v[1] for v in t.life.values())
    ck('global_lifetime_mass_control',mass<=64*(n+1)*(1+math.ceil(math.log2(n+1))))
    ck('total_record_changes_accounted',total<=debit)
    ck('max_height_guard',t.root.level<=1+math.ceil(math.log(max(1,2*n),B)))
    C['actual_max_lifetime_mass']+=mass; C['actual_record_recolors']+=total;C['literal_insertions']+=n;C['interval_sequences']+=1

# Small independent semantic-table comparisons, and larger nested/arbitrary sequences
rng=random.Random(1731)
for _ in range(35):
    seq=[(0,5),(1,3),(3,7),(5,9),(7,8),(9,12)]
    rng.shuffle(seq);run(seq,True)
for _ in range(24):
    seq=[]
    for track in range(rng.randrange(2,5)):
        x=rng.randrange(5)
        for _ in range(rng.randrange(6,16)):
            r=x+rng.randrange(1,14);seq.append((x,r));x=r+rng.randrange(0,4)
    rng.shuffle(seq);run(seq,False)
for seq in [ [(i,i+2) for i in range(120)],[(2*i,2*i+1) for i in range(100)]+[(0,201)],[(i,200-i) for i in range(5)]+[(i,i+1) for i in range(100)],[(i,i+7) for i in reversed(range(140))]]:
    # Keep k<=7; the last input has maximum overlap 7 and relation enumeration
    # would be large, so choose a lower-depth version preserving adversarial order.
    if max(sum(l<=x<r for l,r in seq) for x in range(-2,205))>4:seq=[(l,min(r,l+3)) for l,r in seq]
    run(seq,False)

# Fixed host: exact connected-cluster relations and explicit witness.
class Cl:
    def __init__(self,edges,all_edges,ch=()):
        self.edges=set(edges);self.ch=list(ch)
        self.V=set(x for e in edges for x in e)
        self.bd=tuple(sorted(x for x in self.V if any(x in e and e not in self.edges for e in all_edges)))
        ck('host_two_boundary',len(self.bd)<=2)
    def nodes(self):
        yield self
        for c in self.ch:yield from c.nodes()
def host_tree(edges):
    ee=[tuple(sorted(e)) for e in edges];E=set(ee)
    def go(rows):
        if len(rows)==1:return Cl(rows,E)
        m=len(rows)//2
        a,b=go(rows[:m]),go(rows[m:])
        ck('clusters_meet_one_vertex',len(a.V&b.V)==1)
        return Cl(rows,E,(a,b))
    return go(ee)
def ctables(v,sub,k):
    for c in v.ch:ctables(c,sub,k)
    v.ext=tuple(sorted(i for i,S in enumerate(sub) if any(x in S for x in v.bd)))
    relevant=sorted(i for i,S in enumerate(sub) if v.V&S)
    vertices=sorted(v.V)
    exact=set()
    for color in product(range(k),repeat=len(relevant)):
        f=dict(zip(relevant,color))
        if all(len({f[i] for i in relevant if x in sub[i]})==sum(x in sub[i] for i in relevant) for x in vertices):
            exact.add(tuple(f[i] for i in v.ext))
    v.rel={}
    if len(v.ch)==0:
        local=relevant
        for z in product(range(k),repeat=len(local)):
            f=dict(zip(local,z))
            if all(len({f[i] for i in local if x in sub[i]})==sum(x in sub[i] for i in local) for x in vertices):
                v.rel[tuple(f[i] for i in v.ext)]=(f,())
        v.local=tuple(local)
    else:
        a,b=v.ch
        v.local=tuple(sorted(set(a.ext)|set(b.ext)))
        for x,y in product(a.rel,b.rel):
            if compat(a.ext,x,b.ext,y):
                f=dict(zip(a.ext,x));f.update(zip(b.ext,y))
                v.rel[tuple(f[i] for i in v.ext)]=(f,(x,y))
    ck('host_exact_boundary_relation',exact==v.rel.keys())
    C['host_semantic_assignments']+=k**len(relevant)

def cpaint(v,outer,colors,old,full,ch,sub):
    ck('host_outer_feasible',outer in v.rel)
    oo=old.get(id(v)); ok=False
    if oo and oo[0]==v.local and oo[1]==v.ext:
        f=oo[2]
        ok=tuple(f[i] for i in v.ext)==outer and ((all(tuple(f[i] for i in c.ext) in c.rel for c in v.ch)) if v.ch else all(len({f[i] for i in v.local if x in sub[i]})==sum(x in sub[i] for i in v.local) for x in v.V))
    if full or not ok:
        if not full:
            ch.append(sum(bool(v.V&S) and not any(x in S for x in v.bd) for S in sub))
            C['host_local_reconstruction']+=1
        f,p=v.rel[outer];full=True
    else:f=oo[2];p=tuple(tuple(f[i] for i in c.ext) for c in v.ch)
    for i,c in f.items():
        if i not in v.ext:colors[i]=c
        else:ck('host_fixed_boundary_color',colors[i]==c)
    for c,x in zip(v.ch,p):cpaint(c,x,colors,old,full,ch,sub)

def host_run(edges,subs):
    v=host_tree(edges)
    sub=[];colors={};k=1
    for S in subs:
        ctables(v,sub,k)
        old={id(z):(z.local,z.ext,{i:colors[i] for i in z.local}) for z in v.nodes()}
        oldrel={id(z):(z.ext,set(z.rel)) for z in v.nodes()}
        before=colors.copy();sub.append(S)
        knew=max(sum(x in S for S in sub) for x in v.V)
        ctables(v,sub,knew)
        for z in v.nodes():
            e,r=oldrel[id(z)]
            if knew==k and e==z.ext:ck('host_semantic_shrink',set(z.rel)<=r)
        ch=[]
        cpaint(v,(),colors,old if knew==k else {},False,ch,sub);k=knew
        ck('host_explicit_every_record',set(colors)==set(range(len(sub))))
        ck('host_optimal_actual_palette',len(set(colors.values()))==k)
        for a,b in combinations(range(len(sub)),2):
            ck('host_literal_intersection_color',not(sub[a]&sub[b]) or colors[a]!=colors[b])
        ck('host_recourse_charge',sum(colors[i]!=c for i,c in before.items())<=sum(ch))
        C['host_subtree_insertions']+=1
    ck('host_internal_mass',sum(sum(bool(z.V&S) and not any(x in S for x in z.bd) for S in sub) for z in v.nodes())<=len(sub)*(2+math.ceil(math.log2(len(edges)))))

for _ in range(25):
    m=6;edges=[(i,i+1) for i in range(m)]
    subs=[set(range(a,b+1)) for a,b in [(0,2),(1,4),(3,5),(5,6),(0,0),(2,3)]]
    rng.shuffle(subs);host_run(edges,subs)
for _ in range(25):
    m=6;edges=[(0,i) for i in range(1,m+1)]
    subs=[{0,1,2},{0,3},{4},{1},{0,4,5},{6}]
    rng.shuffle(subs);host_run(edges,subs)
print(json.dumps({'checks':dict(sorted(C.items())),'total':sum(C.values()),'scope':'literal interval endpoint split/record coloring and fixed host cluster exact controls, not timing'},sort_keys=True,indent=2))
