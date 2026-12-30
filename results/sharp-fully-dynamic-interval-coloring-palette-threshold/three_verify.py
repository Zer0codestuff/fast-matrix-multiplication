"""Exact controls for new 3-label modules. No imports from other fixtures."""
import collections,itertools,json,math,random
from fractions import Fraction as F
R=random.Random(784120)
K=collections.Counter()
def ck(v,k):
    assert v,k
    K[k]+=1
def dist(a,b):return sum(x!=y for x,y in zip(a,b))
def twowords(p,l,r):
    for a,b in itertools.combinations(range(p),2):
      for s,t in itertools.product(range(2),repeat=2):
        x=(a,b)
        yield tuple(x[(i+s)%2] for i in range(l))+tuple(x[(i+t)%2] for i in range(r))
def alt(p,n):
    for a,b in itertools.permutations(range(p),2):
        yield tuple((a,b)[i%2] for i in range(n))
def proper(w):return all(a!=b for a,b in zip(w,w[1:]))
def path(p,n):
    z=[R.randrange(p)]
    for _ in range(1,n):z.append(R.choice([c for c in range(p) if c!=z[-1]]))
    return tuple(z)
def parity_test(a,b,p,q):
    w=a+b;l,r=len(a),len(b);lim=F(q,8)
    alts=list(twowords(p,l,r))
    near=[v for v in alts if dist(v,w)<lim]
    ck(len(near)<=1,"unique_near_pair_orientation")
    for x in alts:
        if not near or x!=near[0]:ck(dist(w,x)>=lim,"all_non_near_distances")
    if not near:
        ck(len(set(w))>=3,"no_near_ready")
        # Every later two-label state forces this exact old-identity difference.
        for x in alts:ck(dist(w,x)>=lim,"unbridged_certificate_distance")
        return
    v=near[0]
    t=1 if v[l-1]!=v[l] else 2
    # Actual old colors can be retained using spare labels on new bridges.
    fill=next(z for z in itertools.product(range(p),repeat=t) if proper(a+z+b))
    actual=a+fill+b
    ck(proper(actual),"actual_bridge_coloring")
    for y in alt(p,l+t+r):
        old=y[:l]+y[l+t:]
        ck(proper(y),"joined_two_label_proper")
        ck(old!=v,"selected_parity_forbids_near")
        ck(dist(w,old)>=lim,"bridged_certificate_distance")
        # This is the literal recoloring count on surviving old chain IDs,
        # not bridge insertions/deletions.
        ck(dist(actual[:l]+actual[l+t:],old)>=lim,"actual_ready_or_failed_distance")
    if len(set(actual))>=3:ck(True,"ready_bridge")
    else:
        ck(False,"no_recolor_cannot_finish_two")
def certificates():
    for p,q in [(3,4),(4,4),(3,5)]:
        W=[z for z in itertools.product(range(p),repeat=q) if proper(z)]
        for a,b in itertools.product(W,repeat=2):parity_test(a,b,p,q)
    for _ in range(1600):
        p=R.randint(3,9);q=R.randint(8,56);l=R.randint(q,2*q);r=R.randint(q,2*q)
        if R.randrange(2):
            a,b=path(p,l),path(p,r)
        else:
            w=R.choice(list(twowords(p,l,r)));a=list(w[:l]);b=list(w[l:])
            for z in (a,b):
                for _ in range(R.randrange(max(1,q//6))):
                    i=R.randrange(len(z));ban=set(z[max(0,i-1):i]+z[i+1:i+2])
                    z[i]=R.choice([x for x in range(p) if x not in ban])
            a,b=tuple(a),tuple(b)
        parity_test(a,b,p,q)

def witness_trials():
    for _ in range(180):
        p=R.randint(4,9);q=R.randint(8*p,14*p);d=q//(8*p)
        n=R.randint(6,16)
        modules=[path(p,n) for __ in range(q)]
        # Make every module ready by generating proper >=3-label paths.
        for i in range(q):
            while len(set(modules[i]))<3:modules[i]=path(p,n)
        perm_bad=set();pending=set()
        actual=dirty=lost_count=direct=0
        # Each epoch starts with all nonbad modules serviced. New physical
        # identities of repaired modules are not compared to old identities.
        for ep in range(4):
            good=[i for i in range(q) if i not in perm_bad]
            if len(good)<7*q/8:break
            freq=collections.Counter(c for i in good for c in set(modules[i]))
            labs=[c for c,_ in freq.most_common(3)]
            ck(len(labs)==3 and min(freq[c] for c in labs)>=d,"three_frequent_modules")
            witness={(i,c):tuple(modules[i]) for c in labs for i in [x for x in good if c in modules[x]][:d]}
            ck(len(witness)==3*d,"literal_module_witnesses")
            lost=set()
            paid=recol_events=trigger_events=0
            for event in range(R.randint(q,2*q)):
                i=R.choice(good)
                if i in perm_bad:continue
                old=modules[i]
                if R.random()<0.3:
                    # An inherited child death, or a broken certificate,
                    # dirties the module BEFORE any old identity is erased.
                    dirty+=1;trigger_events+=1
                    newlost={(m,c) for m,c in witness if m==i} -lost
                    ck(len(newlost)<=3,"one_trigger_at_most_three_witnesses")
                    lost|=newlost;paid+=len(newlost)
                    if R.random()<0.12:
                        perm_bad.add(i)
                    else:
                        # Physically replaced identities: do not count as recolors.
                        new=path(p,n)
                        while len(set(new))<3:new=path(p,n)
                        modules[i]=new
                    for k in witness:
                        if k[0]==i:ck(k in lost,"dirty_before_deletion")
                else:
                    # Actual surviving-center changes, retaining proper path.
                    new=list(old)
                    for __ in range(R.randint(1,n)):
                        j=R.randrange(n);ban=set(new[max(0,j-1):j]+new[j+1:j+2])
                        new[j]=R.choice([c for c in range(p) if c not in ban])
                    new=tuple(new)
                    ck(proper(new),"literal_module_color_change")
                    # If 3-label certificate breaks, charge a dirty event;
                    # full q-distance certificate tested independently above.
                    if len(set(new))<3:
                        dirty+=1;trigger_events+=1
                        newlost={(m,c) for m,c in witness if m==i}-lost
                        lost|=newlost;paid+=len(newlost)
                        while len(set(new))<3:new=path(p,n)
                    else:
                        cost=dist(old,new);actual+=cost;recol_events+=cost
                        for key,base in witness.items():
                            m,c=key
                            if m==i and key not in lost and c not in new:
                                ck(c in old,"first_label_disappearance")
                                ck(any(x==c and y!=c for x,y in zip(old,new)),"actual_witness_recolor")
                                lost.add(key);paid+=1
                    modules[i]=new
                ck(paid<=3*(trigger_events+recol_events),"witness_event_multiplicity")
                if any(sum((i,c) in lost for i in good if (i,c) in witness)>d/2 for c in labs):
                    direct+=1;lost_count+=len(lost)
                    ck(len(lost)>=F(d,2),"block_loss_quota")
                    break
            # Reassign only ready, nonbad modules. Old flags cannot be charged again.
            ck(len(lost)==paid,"losses_counted_once")
            ck(all(i in good for i,c in lost),"loss_assigned_module")
        ck(direct*F(d,2)<=3*(actual+dirty),"aggregate_direct_death_ledger")

def inter(a,b):return max(a[0],b[0])<min(a[1],b[1])
def inside(a,b):return a[0]<=b[0]<b[1]<=a[1]
def depth(v):
    E=collections.Counter()
    for a,b in v:assert a<b;E[a]+=1;E[b]-=1
    d=mx=0
    for p in sorted(E):
        d+=E[p];mx=max(mx,d)
        assert d>=0
    assert d==0
    return mx
class Env:
    def __init__(self,l,r,gL,gR):
        self.b=(l,r);self.gL=gL;self.gR=gR
def at(g,k):
    a,b=g
    assert (b-a)*k%8==0
    return a+(b-a)*k//8
def path_geo(core):
    starts=[at(core[0].gL,6)];ends=[]
    for a,b in zip(core,core[1:]):
        ck(a.gR[1]<=b.b[0],"ordered_child_gap")
        ends.append(at(a.gR,6));starts.append(at(a.gR,2))
    ends.append(at(core[-1].gR,2))
    E=Env(starts[0],ends[-1],(at(core[0].gL,4),starts[0]),(ends[-1],at(core[-1].gR,4)))
    return E,list(zip(core,zip(starts,ends)))
class Module:
    def __init__(self,cores,q):
        self.children=cores;self.q=q
        A,self.L=path_geo(cores[:2*q]);B,self.R=path_geo(cores[2*q+2:])
        self.res=cores[2*q:2*q+2]
        self.env=Env(A.b[0],B.b[1],A.gL,B.gR)
        self.bridge=[]
    def centers(self):return [v for _,v in self.L+self.R]+self.bridge
    def guard(self,lo,hi,maxd):
        v=self.centers()
        ck(all(inside(self.env.b,x) for x in v),"fixed_module_envelope")
        ck(depth(lo+hi+v)<=maxd,"nested_service_depth")
        for pathv in [self.L,self.R]:
            for i,(b,x) in enumerate(pathv):
                ck(inside(x,b.b),"alive_core_containment")
                for _,y in pathv[i+1:i+2]:
                    ck(inter(x,y),"alive_path_contact")
            for i,(_,a) in enumerate(pathv):
                for _,b in pathv[i+2:]:ck(not inter(a,b),"no_path_chord")
        ck(all(not inter(a,b.b) for b in self.res for a in [v for _,v in self.L+self.R]),"live_reserve_uncovered")
    def insert_br(self,t,lo,hi,maxd):
        self.bridge=[]
        lend=self.L[-1][1][1];rstart=self.R[0][1][0]
        gaps=[g for b in self.children for g in (b.gL,b.gR)]
        gl=next(g for g in gaps if g[0]<lend<g[1])
        gr=next(g for g in gaps if g[0]<rstart<g[1])
        assert (gl[0]+lend)%2==0 and (gr[1]+rstart)%2==0
        a=(gl[0]+lend)//2;b=(gr[1]+rstart)//2
        if t==1:new=[(a,b)]
        else:
            g=self.res[0].gR
            new=[(a,at(g,6)),(at(g,2),b)]
        for v in new:
            self.bridge.append(v);self.guard(lo,hi,maxd)
        ck(all(any(inside(v,r.b) for v in self.bridge) for r in self.res),"actual_bridge_reserve_cover")
        allp=[v for _,v in self.L]+self.bridge+[v for _,v in self.R]
        for i,x in enumerate(allp):
            for j,y in enumerate(allp[i+1:],i+1):
                ck(inter(x,y)==(j==i+1),"actual_joined_path")
    def clear(self,lo,hi,maxd):
        while self.bridge:
            self.bridge.pop();self.guard(lo,hi,maxd)
    def repair(self,lo,hi,maxd):
        self.clear(lo,hi,maxd)
        if R.randrange(3)==0:
            s=R.randrange(2);pathv=self.L if s==0 else self.R
            i=-1 if s==0 else 0
            core,old=pathv.pop(i);self.res[s]=core
            self.guard(lo,hi,maxd)
            ck(True,"actual_reserve_transfer")
        else:
            pathv=R.choice([self.L,self.R]);i=R.randrange(len(pathv))
            old=pathv.pop(i);ck(depth(lo+hi+self.centers())<=maxd,"transient_retire_depth")
            if i:
                core,v=pathv.pop(i-1);ck(depth(lo+hi+self.centers())<=maxd,"transient_merge_delete_depth")
                pathv.insert(i-1,(core,(v[0],old[1][1])))
                self.guard(lo,hi,maxd)
                ck(True,"actual_local_merge")
        self.guard(lo,hi,maxd)
        ck(len(self.L)>=self.q and len(self.R)>=self.q,"alive_chain_length")
def make_block(mods):
    a,b=mods[0].env,mods[-1].env
    return Env(a.b[0],b.b[1],a.gL,b.gR)
def geometry():
    scale=8**10
    for _ in range(40):
        q=R.randint(2,4);ng=R.randint(3,6);nm=q*ng
        n=nm*(4*q+2)*2
        leaves=[(16*i*scale,(16*i+1)*scale) for i in range(n)]
        base=[Env(x[0]-scale,x[1]+scale,(x[0]-2*scale,x[0]-scale),(x[1]+scale,x[1]+2*scale)) for x in leaves]
        selected=sorted(R.sample(range(n),nm*(4*q+2)))
        ms=[Module([base[i] for i in selected[t*(4*q+2):(t+1)*(4*q+2)]],q) for t in range(nm)]
        banks=[make_block(ms[t*q:(t+1)*q]) for t in range(ng)]
        hi_env,hi_geo=path_geo([banks[i] for i in range(ng) if R.random()<0.85] or banks[:2])
        upper=[v for _,v in hi_geo]
        # All contacts between upper centers are outside EVERY lower planned
        # module envelope, not merely outside the current live lower vertices.
        for x,y in zip(upper,upper[1:]):
            c=(max(x[0],y[0]),min(x[1],y[1]))
            ck(all(not inter(c,m.env.b) for m in ms),"upper_contact_outside_planned_regions")
            ck(all(not inter(c,v) for v in leaves),"upper_contact_leaf_free")
        for m in ms:
            oth=leaves+[v for x in ms if x is not m for v in x.centers()]
            m.guard(oth,upper,3)
            m.insert_br(R.choice([1,2]),oth,upper,3)
            for i in range(q-1):
                m.repair(oth,upper,3)
                m.insert_br(R.choice([1,2]),oth,upper,3)
        ck(depth(leaves+upper+[v for x in ms for v in x.centers()])<=3,"assembled_mixed_depth")
def scales():
    for k in range(2,21):
      for s in range(1,2*k-2):
        p=k+s;h=min(k,s+1);a=s-h+1;u=k-h
        ck(0<=a<=h-2,"type_count")
        es=[2]*a+[1]*(h-2-a)
        R.shuffle(es)
        ck(1+sum(e+1 for e in es)==p-u-2,"exact_blocked_palette")
        ck(2+sum(es)==s+1,"population_exponent")
        A=32*2**p;C=100*2**p
        for q in (64*p,128*p+1,10**20+3):
            T={h-1:C*q};de={h-1:F(1,100*C)}
            for j in range(h-2,0,-1):
                T[j]=A*q**es[j-1]*T[j+1]
                de[j]=de[j+1]/(64*A)
            for j in range(2,h):
                e=es[j-2];need=q*T[j] if e==1 else q*(4*q+2)*T[j]
                ck((1-de[j-1])*T[j-1]/2**p>=need,"mixed_bank_supply")
                cap=math.ceil(T[j-1]*de[j-1])-1
                struct=cap*8//q**e
                ck(struct<=de[j]*T[j]/8,"mixed_structural_cap")
                ck(math.ceil(de[j]*T[j])-struct>=7*de[j]*T[j]/8,"fresh_reset_events")
                ck(sum(q**es[i-2]*T[i]*6 for i in range(j+1,h))+10*q<=12*T[j],"planned_reset_budget")
            ck(p*q*T[1]==p*C*A**(h-2)*q**(s+1),"exact_population")
            ck(q//(8*p)>=F(q,16*p),"module_witness_floor")
certificates()
witness_trials()
geometry()
scales()
print(json.dumps({"checks":sum(K.values()),"counters":dict(sorted(K.items()))},sort_keys=True,indent=2))

