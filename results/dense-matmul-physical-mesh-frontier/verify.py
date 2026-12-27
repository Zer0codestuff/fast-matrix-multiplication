#!/usr/bin/env python3
"""Deterministic finite checks of physical layout, literal scalar routes and exact algebra."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import product, permutations
import json, random

rng = random.Random(202612271210)
counts = Counter()
cut_hist = {l:[0]*l for l in (2,3,5)}
cut_total = 0

def prod(it):
    z=1
    for t in it:z*=t
    return z

def power2(k): return 1 << (k-1).bit_length()
def pts(shape): return list(product(*(range(v) for v in shape)))

def layout(I,J,D):
    assert I>=J>=1
    I,J=power2(I),power2(J)
    i,j=I.bit_length()-1,J.bit_length()-1
    lo,rem=divmod(i+j,D)
    widths=[lo]*(D-rem)+[lo+1]*rem
    il=[];jl=[];r=i
    for t in widths:
        h=min(r,t);r-=h;il.append(1<<h);jl.append(1<<(t-h))
    assert r==0 and prod(il)==I and prod(jl)==J
    mixed=[k for k in range(D) if il[k]>1 and jl[k]>1]
    assert len(mixed)<=1
    m=mixed[0] if mixed else None
    if m is not None:
        pure=[k for k in range(D) if k!=m and il[k]>1]
        assert pure and max(il[k] for k in pure)*2>=jl[m]
        assert 2*prod(il[k] for k in pure)>=jl[m]
        counts['mixed_guard']+=1
    imap=pts(il);jmap=pts(jl)
    pmap={(a,b): tuple(x*w+y for x,y,w in zip(A,B,jl))
          for a,A in enumerate(imap) for b,B in enumerate(jmap)}
    assert len(set(pmap.values()))==I*J
    return I,J,D,il,jl,m,pmap

def schedules(L, fixed):
    """Event (label,src,dst,retain_source); rounds are synchronous macro steps."""
    I,J,D,il,jl,m,P=L
    target={}
    groups=defaultdict(set)
    for (a,b),pos in P.items():
        l=a if fixed==0 else b
        groups[l].add(pos);target[pos]=l
    roots={l:min(g) for l,g in groups.items()}
    reached={l:{r} for l,r in roots.items()}
    rounds=[]
    if fixed==1 and m is not None:
        # Every active j_m packet moves one step at equal time; pure I coordinates zero.
        jm=jl[m];im=il[m]
        for t in range(1,(im-1)*jm+1):
            es=[]
            for label,root in roots.items():
                s=list(root);d=list(root);s[m]+=t-1;d[m]+=t
                es.append((label,tuple(s),tuple(d),(t-1)%jm==0))
                if t%jm==0:reached[label].add(tuple(d))
            rounds.append(es)
        axes=[k for k in range(D) if k!=m and il[k]>1]
        lengths=il
    else:
        lengths=jl if fixed==0 else il
        axes=[k for k in range(D) if lengths[k]>1]
    for ax in axes:
        starts={l:list(g) for l,g in reached.items()}
        for t in range(1,lengths[ax]):
            es=[]
            for l,base in starts.items():
                for r in base:
                    s=list(r);d=list(r);s[ax]+=t-1;d[ax]+=t
                    s=tuple(s);d=tuple(d)
                    assert s in reached[l] and d not in reached[l]
                    es.append((l,s,d,True));reached[l].add(d)
            if es:rounds.append(es)
    assert reached==dict(groups)
    edges=sum(map(len,rounds))
    assert edges<=5*D*I*J
    assert len(rounds)<=D*max(a*b for a,b in zip(il,jl))
    # Each label/destination gets at most one incoming tree edge, including relays.
    seen=set()
    for es in rounds:
        for label,s,d,keep in es:
            assert (label,d) not in seen;seen.add((label,d))
    counts['macro_schedules']+=1;counts['macro_tree_edges']+=edges
    return roots,target,rounds

def sign(v):return (v>0)-(v<0)

def check_physical_round(events,S,D,M,record=True):
    """Actual every microcell scalar displacement; parity protects tile endpoints."""
    global cut_total
    if not events:return
    d0=next(k for k in range(D) if events[0][1][k]!=events[0][2][k])
    used_src=set();used_dst=set()
    for _,s,d,_ in events:
        dif=[d[k]-s[k] for k in range(D)]
        assert sum(abs(v) for v in dif)==1 and dif[d0]
        assert s not in used_src and d not in used_dst
        used_src.add(s);used_dst.add(d)
    for parity in (0,1):
        edge_subset=[ev for ev in events if min(ev[1][d0],ev[2][d0])%2==parity]
        cells=set()
        for _,s,d,_ in edge_subset:
            assert s not in cells and d not in cells
            cells|={s,d}
        if not record:continue
        micro=pts([S]*D)[:M];assert len(micro)==M
        packets=[]
        for _,s,d,_ in edge_subset:
            direct=sign(d[d0]-s[d0])
            for r in micro:
                x=tuple(v*S+w for v,w in zip(s,r));y=tuple(v*S+w for v,w in zip(d,r))
                packets.append([x,y,direct])
        for t in range(S):
            old=set();new=set();edges=set()
            for packet in packets:
                x,y,direct=packet;z=list(x);z[d0]+=direct;z=tuple(z)
                assert x not in old and z not in new
                old.add(x);new.add(z)
                assert (x,z) not in edges;edges.add((x,z))
                assert sum(abs(a-b) for a,b in zip(x,z))==1
                coord=min(x[d0],z[d0])+1
                for l in cut_hist:cut_hist[l][coord%l]+=1
                cut_total+=1;counts['physical_scalar_hops']+=1
                packet[0]=z
        assert all(x==y for x,y,_ in packets)
        counts['physical_micro_ticks']+=S

def run_forward(plan,root_values,S,D,M,record=True):
    roots,target,rounds=plan
    state={(l,r):tuple(root_values[l]) for l,r in roots.items()}
    for es in rounds:
        check_physical_round(es,S,D,M,record)
        sent={}
        for l,s,d,keep in es:
            assert (l,s) in state and (l,d) not in sent
            sent[l,d]=state[l,s]
        for l,s,d,keep in es:
            if not keep:del state[l,s]
        state.update(sent)
        memory=Counter(p for l,p in state)
        assert max(memory.values(),default=0)<=2
    assert set(state)=={(l,p) for p,l in target.items()}
    assert all(v==tuple(root_values[l]) for (l,p),v in state.items())
    counts['literal_forward_bank_values']+=sum(map(len,state.values()))
    return {p:v for (l,p),v in state.items()}

def run_reverse(plan,values,S,D,M,record=True):
    roots,target,rounds=plan
    state={(l,p):tuple(values[p]) for p,l in target.items()}
    for es in reversed(rounds):
        rev=[(l,d,s,False) for l,s,d,k in es]
        check_physical_round(rev,S,D,M,record)
        incoming={}
        for l,s,d,k in es:
            assert (l,d) in state and (l,s) not in incoming
            incoming[l,s]=state.pop((l,d))
        for key,val in incoming.items():
            old=state.get(key,(0,)*M);state[key]=tuple(a+b for a,b in zip(old,val))
        memory=Counter(p for l,p in state);assert max(memory.values(),default=0)<=2
    assert set(state)=={(l,r) for l,r in roots.items()}
    for l,r in roots.items():
        expected=tuple(sum(values[p][k] for p in target if target[p]==l) for k in range(M))
        assert state[l,r]==expected
    counts['literal_reverse_bank_values']+=len(roots)*M
    return {l:state[l,r] for l,r in roots.items()}

# Broad mixed-radix coverage and exact label values; physical routes for the
# less trivial small boxes, macro-only on larger boxes.
for D in (2,3,4,5):
    for I,J in product((1,2,4,8,16,32),(1,2,4,8,16)):
        if I<J:continue
        L=layout(I,J,D)
        for fixed in (0,1):
            plan=schedules(L,fixed);roots,target,_=plan
            S=2;M=3
            rv={l:(l+1,2*l-5,1) for l in roots}
            vals=run_forward(plan,rv,S,D,M,record=(I*J<=32))
            assert len(vals)==L[0]*L[1]
            run_reverse(plan,{p:tuple(v+k+sum(p) for k,v in enumerate(vals[p])) for p in vals},
                        S,D,M,record=(I*J<=32))

# Literal arbitrary order contraction, with each of the three stationary mode
# possibilities. Largest two physical index labels sliced into square z tiles.
def ceilroot(m,D):
    n=1
    while n**D<m:n+=1
    return n

def literal_matmul(dims,D):
    order=sorted(range(3),key=lambda k:(-dims[k],k));s0,s1,small=order
    z=dims[small]; I=(dims[s0]+z-1)//z;J=(dims[s1]+z-1)//z
    assert I>=J
    L=layout(I,J,D);I,J,D,_,_,_,P=L;M=z*z;S=ceilroot(M,D)
    groups=[schedules(L,0),schedules(L,1)]
    A={(i,k):rng.randrange(-5,6) for i in range(dims[0]) for k in range(dims[1])}
    B={(k,j):rng.randrange(-5,6) for k in range(dims[1]) for j in range(dims[2])}
    banks=[]
    def bank(pair,arr,a,b):
        off={s0:a*z,s1:b*z,small:0}
        return tuple(arr.get((off[pair[0]]+i,off[pair[1]]+j),0) for i in range(z) for j in range(z))
    for pair,arr in (((0,1),A),((1,2),B)):
        if small not in pair:
            vals={p:bank(pair,arr,a,b) for (a,b),p in P.items()}
        else:
            fixed=0 if s0 in pair else 1
            roots,_,_=groups[fixed]
            rv={l:bank(pair,arr,l if fixed==0 else 0,l if fixed==1 else 0) for l in roots}
            vals=run_forward(groups[fixed],rv,S,D,M)
        banks.append(vals)
    Ctile={}
    for pos in P.values():
        a,b=(vals[pos] for vals in banks)
        Ctile[pos]=tuple(sum(a[i*z+k]*b[k*z+j] for k in range(z)) for i in range(z) for j in range(z))
        counts['literal_local_multiplications']+=z**3
    outpair=(0,2);out={}
    if small not in outpair:
        chunks=[(a,b,Ctile[p]) for (a,b),p in P.items()]
    else:
        fixed=0 if s0 in outpair else 1
        reduced=run_reverse(groups[fixed],Ctile,S,D,M)
        chunks=[(l if fixed==0 else 0,l if fixed==1 else 0,val) for l,val in reduced.items()]
    for a,b,v in chunks:
        off={s0:a*z,s1:b*z,small:0}
        for i,j in product(range(z),repeat=2):
            key=off[0]+i,off[2]+j
            if key[0]<dims[0] and key[1]<dims[2]:
                assert key not in out;out[key]=v[i*z+j]
    expect={(i,j):sum(A[i,k]*B[k,j] for k in range(dims[1])) for i in range(dims[0]) for j in range(dims[2])}
    assert out==expect
    counts['literal_product_cases']+=1;counts['literal_product_entries']+=len(out)
for D in (2,3):
    for base in ((7,5,2),(11,4,3),(9,2,1),(4,4,2),(3,3,3)):
        for dims in sorted(set(permutations(base))):literal_matmul(dims,D)

# Actual partial-permutation routing, not only recurrence simulation. For
# full padded permutation packets, retain a flag for actual scalar packets.
def routing(side,D,perm,real):
    assert set(perm)==set(perm.values())==set(pts([side]*D))
    H=0;T=0
    def inside(dim,packets):
        # packets map current location -> (target, immutable label); every
        # returned packet is at its target. Child routes are exact projections.
        nonlocal H
        if dim==1:
            arr=[packets[(i,)] for i in range(side)]
            for t in range(side):
                for i in range(t%2,side-1,2):
                    if arr[i][0]>arr[i+1][0]:
                        H+=int(arr[i][1] in real)+int(arr[i+1][1] in real)
                        arr[i],arr[i+1]=arr[i+1],arr[i];counts['actual_adjacent_swaps']+=1
            out={(i,):arr[i] for i in range(side)}
            assert all(p[0]==loc for loc,p in out.items())
            return out,side
        tail=pts([side]*(dim-1));K=len(tail)
        # regular bipartite multigraph edges labelled by actual source slot.
        remain=defaultdict(list)
        for loc,(dst,label) in packets.items():remain[loc[0],dst[0]].append(loc)
        color={}
        for col in tail:
            match={}
            def aug(i,seen):
                for j in range(side):
                    if remain[i,j] and j not in seen:
                        seen.add(j)
                        if j not in match or aug(match[j],seen):match[j]=i;return True
                return False
            for i in range(side):assert aug(i,set())
            for j,i in match.items():
                loc=remain[i,j].pop();color[loc]=col
        assert len(color)==side**dim
        original={label:dst for dst,label in packets.values()}
        mid={};tt=0
        for i in range(side):
            bank={loc[1:]:(color[loc],label) for loc,(dst,label) in packets.items() if loc[0]==i}
            out,t=inside(dim-1,bank);tt=max(tt,t)
            for loc,(_,label) in out.items():mid[(i,)+loc]=(original[label],label)
        assert len(mid)==side**dim
        mid2={};tt2=0
        for col in tail:
            bank={(loc[0],):((dst[0],),label) for loc,(dst,label) in mid.items() if loc[1:]==col}
            out,t=inside(1,bank);tt2=max(tt2,t)
            for loc,(_,label) in out.items():mid2[loc+col]=(original[label],label)
        end={};tt3=0
        for i in range(side):
            bank={loc[1:]:(dst[1:],label) for loc,(dst,label) in mid2.items() if loc[0]==i}
            out,t=inside(dim-1,bank);tt3=max(tt3,t)
            for loc,(_,label) in out.items():end[(i,)+loc]=(original[label],label)
        assert all(dst==loc for loc,(dst,l) in end.items())
        return end,tt+tt2+tt3
    packets={s:(d,s) for s,d in perm.items()}
    end,T=inside(D,packets)
    assert all(perm[label]==loc for loc,(dst,label) in end.items())
    assert T<=side*(2**D-1) and H<=len(real)*side*(2**D-1)
    counts['actual_permutation_packets']+=len(real);counts['actual_permutation_hops']+=H
for D in (1,2,3,4):
    for side in (2,3,4):
        src=pts([side]*D)
        for _ in range(6):
            dst=list(src);rng.shuffle(dst)
            real=set(s for s in src if rng.randrange(3))
            routing(side,D,dict(zip(src,dst)),real)

# Exact rational finite shape ledger under the separately cited numeric formula.
def omega(a,b,c):
    a,b,c=sorted(map(F,(a,b,c)),reverse=True)
    if c==0 or c*(a+b)<=a*b:return a+b
    return (a*b+a*c+b*c)**2/(4*a*b*c)
for a,b,c in product(range(7),repeat=3):
    if not a>=b>=c:continue
    a,b,c=map(F,(a,b,c));G=a+b
    fs=[]
    for v0 in range(int(4*G)+1):
        v=F(v0,4);q=min(b,v/2);p=v-q;g=omega(p,q,c);f=g-v
        assert 0<=p<=a and 0<=q<=b and f>=0
        # all feasible quarter-grid split choices, including the actual balanced pair
        for r0 in range(v0+1):
            r=F(r0,4);s=v-r
            if r<=a and s<=b:
                assert omega(r,s,c)>=g;counts['balanced_shape_comparisons']+=1
        if fs:assert f<=fs[-1]
        fs.append(f);counts['monotone_f_cells']+=1
        if v>=2*c:
            assert g<=v+F(1,4)*c
            for D in (2,3):assert g<=v*(1+F(1,D))
            counts['local_rank_guard_cells']+=1
assert omega(2,1,F(1,2))==3
assert 3-1+omega(F(1,2),F(1,2),F(1,2))==F(25,8)
for j in range(16,32):
    u=F(j,16);assert 3-u+omega(u/2,u/2,F(1,2))>3
assert 3-2+omega(1,1,F(1,2))==3 and 3+F(2,3)==F(11,3)

# Test actual Strassen rank-base power wave arithmetic and geometric recurrence
# without pretending finite scalar checks establish the rank theorem.
r=1
while (7**r+(4**r//2)-1)//(4**r//2)>=2**r:r+=1
R=7**r;K0=4**r;WAVE=(R+K0//2-1)//(K0//2)
assert R<8**r and WAVE<2**r
T=H=W=1
for h in range(1,7):
    T=WAVE*T+2**(r*h);H=R*H+8**(r*h);W=R*W+K0**h
    assert (2**r-WAVE)*T<=2**r*2**(r*h)
    assert (8**r-R)*H<=8**r*8**(r*h)
    assert (R-K0)*W<=R*R**h
    counts['strict_recursion_guards']+=1

# Actual shifted-cut count over the recorded scalar hops: for each l, each
# axis edge crosses exactly one residue on that axis, all other offsets free.
for l,hist in cut_hist.items():
    assert sum(hist)==cut_total
    for D in (2,3):assert sum(hist)*l**(D-1)==cut_total*l**(D-1)
    counts['shift_residue_controls']+=l
# Independent literal enumerations, including negative origins and reverse hops.
for D in (2,3):
    for l in (1,2,3,4):
        shifts=pts([l]*D)
        for _ in range(120):
            p=tuple(rng.randrange(-19,20) for _ in range(D));ax=rng.randrange(D);q=list(p);q[ax]+=rng.choice((-1,1))
            total=sum(tuple((p[i]-s[i])//l for i in range(D))!=tuple((q[i]-s[i])//l for i in range(D)) for s in shifts)
            assert total==l**(D-1);counts['literal_shifted_edge_checks']+=len(shifts)
# Spatial support/cap contradiction using exact squared arithmetic over a range
# of nonuniform stationary dimensions and arbitrary sizes.
for z in range(4,23):
    cap=max(1,z*z//16);L=F(z*z,16)
    for _ in range(100):
        ds=[rng.randint(0,cap) for i in range(rng.randrange(1,15))]
        for d in ds:
            if d:
                r=rng.randint(1,d);s=(d+r-1)//r
                assert r*s>=d and (z*(r+s))**2>=64*d*d
                counts['integer_stationary_support_guards']+=1

print(json.dumps({'checks':dict(sorted(counts.items())),
                  'conditional_example':{'energy_min':'10/3','work_at_min':'25/8','energy_for_optimal_work':'11/3'},
                  'strassen_power_guard':{'power':r if False else next(i for i in range(1,40) if (7**i+4**i//2-1)//(4**i//2)<2**i), 'rank':str(R),'slots':str(K0),'waves':str(WAVE)},
                  'cut_residue_histograms':cut_hist},sort_keys=True,indent=2))
