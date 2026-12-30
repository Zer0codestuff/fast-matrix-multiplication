"""Exact scaled physical and accounting controls for EXTENSION.md."""
import collections, fractions, json, math, random
F=fractions.Fraction
R=random.Random(310428)
counts=collections.Counter()
def ck(v,k):
    assert v, k
    counts[k]+=1
def intersects(a,b):
    return max(a[0],b[0])<min(a[1],b[1])
def contains(a,b):
    return a[0]<=b[0] and b[1]<=a[1]
def depth(intervals):
    e=collections.Counter()
    for a,b in intervals:
        assert a<b
        e[a]+=1;e[b]-=1
    d=mx=0
    for p in sorted(e):
        d+=e[p];mx=max(mx,d)
        assert d>=0
    assert d==0
    return mx
class Block:
    def __init__(self,l,r,gL,gR,children=(),centers=()):
        self.env=(l,r);self.gL=gL;self.gR=gR
        self.children=list(children);self.centers=list(centers)
def gap_empty(gap,physical):
    return all(not intersects(gap,v) for v in physical)
def validate_blocks(blocks,physical):
    for i,b in enumerate(blocks):
        ck(b.gL[0]<b.gL[1]<=b.env[0]<b.env[1]<=b.gR[0]<b.gR[1],"exterior_order")
        ck(gap_empty(b.gL,physical),"lower_free_exterior")
        ck(gap_empty(b.gR,physical),"lower_free_exterior")
        if i:
            ck(blocks[i-1].env[1]<=b.env[0],"disjoint_envelopes")
        for child,c in zip(b.children,b.centers):
            ck(contains(c,child.env) and contains(b.env,c),"cover_child")
def leaf_bank(n,groupsize):
    scale=8**9
    leaves=[(16*i*scale,(16*i+1)*scale) for i in range(n)]
    blocks=[]
    for i in range(0,n-groupsize+1,groupsize):
        a,b=leaves[i][0]-2*scale,leaves[i+groupsize-1][1]+2*scale
        blocks.append(Block(a,b,(a-scale,a),(b,b+scale)))
    validate_blocks(blocks,leaves)
    return leaves,blocks
def piece(g,p):
    v=(g[1]-g[0])*p
    assert v%8==0
    return g[0]+v//8
def create_path(children):
    # Independent end cuts; do not extend either exposed end into reserve or skipped outer blocks.
    assert children
    left=[piece(children[0].gL,6)]
    right=[]
    for a,b in zip(children,children[1:]):
        assert a.gR[1]<=b.env[0]
        right.append(piece(a.gR,6))
        left.append(piece(a.gR,2))
    right.append(piece(children[-1].gR,2))
    centers=list(zip(left,right))
    # Outside gaps preserved in the respective start/end child free gaps.
    return Block(left[0],right[-1],(piece(children[0].gL,4),left[0]),
                 (right[-1],piece(children[-1].gR,4)),children,centers)
def check_path(block,physical,limit):
    c=block.centers
    for i,x in enumerate(c):
        for j,y in enumerate(c):
            if i<j: ck(intersects(x,y)==(j==i+1),"literal_path_edges")
        for j,b in enumerate(block.children):
            ck(contains(x,b.env) if i==j else not intersects(x,b.env),"unique_selected_core")
    # New same-level overlaps all lie in a true lower-free gap.
    for a,b in zip(c,c[1:]):
        ck(gap_empty((max(a[0],b[0]),min(a[1],b[1])),physical),"free_contact")
    ck(depth(physical+c)<=limit,"physical_depth")
def geom_trial():
    n=R.choice([96,192,384,576])
    physical,pool=leaf_bank(n,R.choice([1,2,3]))
    maxlevel=R.randint(2,5)
    for j in range(2,maxlevel+1):
        q=R.randint(2,4)
        picks=[b for b in pool if R.randrange(5)!=0]
        m=len(picks)//q
        if not m: break
        new=[create_path(picks[i*q:(i+1)*q]) for i in range(m)]
        added=[]
        for b in new:
            check_path(b,physical,j)
            added+=b.centers
        validate_blocks(new,physical+added)
        ck(depth(physical+added)<=j,"joint_physical_depth")
        # Actual arbitrary partial insertion and deletion states, not abstract edges.
        order=added[:];R.shuffle(order)
        for t in (0,1,len(order)//2,len(order)):
            ck(depth(physical+order[:t])<=j,"partial_physical_depth")
        phys0=physical[:]
        physical+=added
        if len(new)>=14 and R.random()<0.65:
            # Literal top two paths with two uncovered reserves, then direct
            # one/two bridge geometries and local merge/transfer paths.
            small=R.randint(3,min(7,(len(new)-2)//4))
            sel=sorted(R.sample(range(len(new)),4*small+2))
            cores=[new[i] for i in sel]
            top_trial(physical,cores,small,j+1)
        if R.random()<0.7:
            # Rebuild from unchanged lower bank with different skips.
            picks2=[b for b in pool if R.randrange(3)!=0]
            m2=len(picks2)//q
            reb=[create_path(picks2[i*q:(i+1)*q]) for i in range(m2)]
            rc=[v for b in reb for v in b.centers]
            validate_blocks(reb,phys0+rc)
            ck(depth(phys0+rc)<=j,"independent_rebuild_depth")
        pool=new

def top_trial(low,cores,q,limit):
    left=cores[:2*q];right=cores[2*q+2:]
    reserves=cores[2*q:2*q+2]
    # Keep real centers with fixed identity intervals. Each repair is literal.
    L=list(zip(left,create_path(left).centers))
    Rr=list(zip(right,create_path(right).centers))
    def live():
        return [v for _,v in L+Rr]
    def guard():
        alltop=live()
        ck(depth(low+alltop)<=limit,"top_physical_depth")
        ck(all(not intersects(v,b.env) for b in reserves for v in alltop),"uncovered_reserve")
        for path in (L,Rr):
            for i,(b,v) in enumerate(path):
                ck(contains(v,b.env),"retained_top_core")
                for j,(_,w) in enumerate(path):
                    if j>i:ck(intersects(v,w)==(j==i+1),"top_repair_path")
        ck(not intersects(L[-1][1],Rr[0][1]),"top_gap")
    # End center overlap contacts lie within the outer free gaps. Split
    # bridge at a lower-free gap right of first reserve.
    def bridges():
        lend=L[-1][1][1];rstart=Rr[0][1][0]
        # Last end lies inside right gap of last left core or retired span.
        gl=next(g for g in [b.gR for b in cores] if g[0]<lend<g[1])
        gr=next(g for g in [g for b in cores for g in (b.gL,b.gR)] if g[0]<rstart<g[1])
        assert (gl[0]+lend)%2==0 and (gr[1]+rstart)%2==0
        a=(gl[0]+lend)//2;b=(gr[1]+rstart)//2
        ck(a<lend<rstart<b,"bridge_contact_ends")
        single=(a,b)
        ck(all(contains(single,r.env) for r in reserves),"both_reserves_covered")
        g=reserves[0].gR
        x,y=piece(g,2),piece(g,6)
        pair=[(a,y),(x,b)]
        ck(contains(pair[0],reserves[0].env) and contains(pair[1],reserves[1].env),"split_reserves")
        ck(depth(low+live()+[single])<=limit,"one_bridge_depth")
        ck(depth(low+live()+pair)<=limit,"two_bridge_depth")
        for i,v in enumerate(live()):
            ck(intersects(single,v)==(i==len(L)-1 or i==len(L)),"one_bridge_actual_edges")
            ck(intersects(pair[0],v)==(i==len(L)-1),"two_bridge_actual_edges")
            ck(intersects(pair[1],v)==(i==len(L)),"two_bridge_actual_edges")
    guard();bridges()
    # Restrict physical tests to core retirements/merges; reserve transfer is
    # already exhaustively checked in the retained original fixture.
    for unused in range(q-1):
        path=R.choice([L,Rr]);idx=R.randrange(len(path))
        old=path.pop(idx)
        ck(depth(low+live())<=limit,"retire_depth")
        # Extend predecessor, if any, only, preserving its own core.
        if idx:
            core,prev=path.pop(idx-1)
            ck(depth(low+live())<=limit,"merge_removal_depth")
            path.insert(idx-1,(core,(prev[0],old[1][1])))
            ck(depth(low+live())<=limit,"merge_insertion_depth")
        guard();bridges()

def palettes():
    for _ in range(3000):
        p=R.randint(3,14);q=R.randint(64*p,128*p)
        k=R.randint(1,p-2)
        S=set(R.sample(range(p),k))
        allowed=set(range(p))-S
        bad=set(R.sample(range(q),R.randrange(q//8+1)))
        path=[]
        for i in range(q):
            cand=(set(range(p)) if i in bad else allowed)
            path.append(R.choice(sorted(cand-set(path[-1:]))))
        freq=collections.Counter(path)
        ck(max(freq.values())<=math.ceil(q/2),"path_label_half")
        ck(sum(freq[c] for c in allowed)>=7*q/8,"outside_inherited")
        d=q//(8*p)
        vals=sorted(allowed,key=lambda x:(-freq[x],x))
        a,b=vals[:2]
        ck(freq[a]>=d and freq[b]>=d,"frequent_pair")
        A=[i for i,x in enumerate(path) if x==a][:d];B=[i for i,x in enumerate(path) if x==b][:d]
        ck(len(set(A+B))==2*d,"distinct_witnesses")
        # A simultaneous actual relabeling preserves proper path colors and
        # forces a full designated-set loss. Explicitly charge only one
        # witness set, then refresh it at the newly displayed colors.
        shifted=[(x+1)%p for x in path]
        ck(all(x!=y for x,y in zip(shifted,shifted[1:])),"targeted_proper_damage")
        for Z,c in [(A,a),(B,b)]:
            ck(sum(shifted[i]==c for i in Z)==0,"targeted_lost_witness")
            ck(sum(path[i]!=shifted[i] for i in Z)==d,"targeted_exact_changes")

        # Change only actual path-local colors preserving proper coloring;
        # recolor desired identities sequentially or use a whole new proper path.
        changed=path[:]
        for j in range(R.randint(1,min(2*q,100))):
            i=R.randrange(q)
            forbidden=set(changed[max(0,i-1):i]+changed[i+1:i+2])
            changed[i]=R.choice(sorted(set(range(p))-forbidden))
        ck(all(x!=y for x,y in zip(changed,changed[1:])),"proper_recolor_tape")
        for Z,c in [(A,a),(B,b)]:
            if sum(changed[i]==c for i in Z)<F(d,2):
                ck(sum(path[i]!=changed[i] for i in Z)>=F(d,2),"direct_physical_loss")
def ledger():
    for p in range(3,19):
      for h in range(2,(p+1)//2+1):
       A=4*2**p; C={h-1:100*2**p}
       for j in range(h-2,0,-1):C[j]=A*C[j+1]
       delta={h-1:F(1,100*C[h-1])}
       for j in range(h-2,0,-1):delta[j]=delta[j+1]/(64*A)
       for q in (64*p,64*p+1,128*p,10**5+1,10**10+7):
        T={j:C[j]*q**(h-j) for j in C}
        ck(T[h-1]//(2**p)>=4*q+2,"top_bank_capacity")
        ck(F(delta[h-1])*T[h-1]/8<=F(q,800),"top_structural_cap")
        for j in range(2,h):
            ck(T[j-1]==A*q*T[j],"bank_ratio")
            ck((1-delta[j-1])*T[j-1]/(2**p)>=q*T[j],"pigeonhole_availability")
            maxinvalid=math.ceil(delta[j-1]*T[j-1])-1
            struct=(maxinvalid*8)//q
            ck(struct<=delta[j]*T[j]/8,"structural_threshold")
            need=math.ceil(delta[j]*T[j])
            ck(need-struct>=F(7,8)*delta[j]*T[j],"direct_threshold")
            ck(sum(q*T[i] for i in T if i>j)+10*q<=11*T[j],"reset_update_budget")
        d=q//(8*p)
        ck(d>=F(q,16*p),"witness_floor")
        for deaths in sorted(set([0,1,q//4,q//2,q-1,q,2*q])):
            if deaths>=q:
                forced=(q-F(q,800))*F(d,2)
            else:
                structural=min(deaths,F(q,800))
                forced=(deaths-structural)*F(d,2)+(q-deaths)*(q//2)
            ck(forced>=F(q*q,40*p),"top_charge")
def finite_damage():
    # Simulate the precise disjoint-parent structural counting on many
    # independent finite child sets, including damage flags that stay set
    # after a physical label returns. Small parameters are not a full
    # asymptotic bank size.
    for _ in range(1000):
        q=R.randint(8,51);m=R.randint(2,29);n=q*m*2
        children=list(range(n));R.shuffle(children)
        groups=[children[i*q:(i+1)*q] for i in range(m)]
        alive=set(children);oldstruct=set();ever=set()
        for __ in range(12):
            new=set(R.sample(children,R.randint(0,max(1,n//40))))-ever
            ever|=new;alive-=new
            bad={i for i,g in enumerate(groups) if 8*len(set(g)-alive)>=q}
            ck(oldstruct<=bad,"monotone_structural_damage")
            ck(len(bad)*q<=8*len(ever),"literal_structural_charges")
            oldstruct=bad
        # A low refresh deletes this parent pool, so it is never made
        # valid again under a changed child recorded palette.
        ck(sum(len(g) for g in groups)==len(set(sum(groups,[]))),"disjoint_children")

for _ in range(140):geom_trial()
palettes();ledger();finite_damage()
print(json.dumps({"checks":sum(counts.values()),"counters":dict(sorted(counts.items()))},indent=2,sort_keys=True))

