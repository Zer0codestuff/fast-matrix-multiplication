#!/usr/bin/env python3
"""Exact uniform-capacity physical prefix witnesses; reduced finite scales."""
import itertools
import json
import random

counts={}
def tick(k,n=1):
    counts[k]=counts.get(k,0)+n

def vals(gates):
    z=[]
    for typ,pp in gates:
        z.append(pp[0] if typ=="const" else
                 1-z[pp[0]] if typ=="not" else 1-z[pp[0]]*z[pp[1]])
    return z

def physical_case(gates,D,L,seed,complete):
    rng=random.Random(seed)
    h=len(gates)
    preds=[() if t=="const" else pp for t,pp in gates]
    succ=[[] for _ in gates]
    for i,pp in enumerate(preds):
        for j in pp:
            assert j<i
            succ[j].append(i)
    assert all(len(s)<=2 for s in succ)
    q=[max(2,6*D+1)+2*L*i for i in range(h)]
    M=q[-1]+L+D+2
    Bs=[q[i]+pp[0]*L if t=="const" else q[i]+2*sum(q[j] for j in pp)+2*len(pp)*L
        for i,(t,pp) in enumerate(gates)]
    Cs=[x+L for x in q]
    b=2*max(Bs+Cs)+2
    F=2*b # reduced exact scale, designated count is 2(b-K)
    # all vertices uniform b; private IDs are consecutive after core resources
    V=lambda i,t:4*i+2*t
    A=lambda i,t:4*i+2*t+1
    core=8*h
    edges=[]
    next_v=core
    logic={}
    fillers=[]
    pads={}
    def add_edge(common):
        nonlocal next_v
        priv=tuple(range(next_v,next_v+7-len(common)))
        next_v+=len(priv)
        assert priv
        edges.append(tuple(common)+priv)
        return len(edges)-1
    for i in range(h):
        for t in (0,1):
            common=[V(i,t),A(i,t)]+[V(j,s) for j in succ[i] for s in (0,1)]
            logic[(i,t)]=[add_edge(common) for _ in range(M)]
            rng.shuffle(logic[(i,t)])
    targets=[(v,K) for i in range(h) for t in (0,1)
             for v,K in ((V(i,t),Bs[i]),(A(i,t),Cs[i]))]
    for ix,(w,K) in enumerate(targets):
        f=4*h+ix
        designated=2*(b-K)
        a=[add_edge([f,w]) for _ in range(designated)]
        c=[add_edge([f]) for _ in range(F-designated)]
        rng.shuffle(a);rng.shuffle(c)
        error=rng.randint(-D,D)
        p=b-K-error
        assert 0<=p<=len(a) and 0<=b-p<=len(c)
        first=a[:p]+c[:b-p]; late=a[p:]+c[b-p:]
        rng.shuffle(first);rng.shuffle(late)
        fillers.append((first,late))
        pads[w]=p
        assert abs(b-p-K)<=D
        tick("exact_physical_pad_counts")
    genuine=len(edges)
    old_private=next_v-core
    dummy=[]
    if complete:
        extra=(-old_private)%7
        P=old_private+extra
        s=P//7
        assert s>=b
        next_v+=extra
        for z in range(b-1):
            for j in range(s):
                e=(core+j,)+tuple(core+a*s+(j+z)%s for a in range(1,7))
                edges.append(e);dummy.append(len(edges)-1)
        if extra:
            edges.append(tuple(range(core+old_private,core+P)))
            dummy.append(len(edges)-1)
    degrees=[0]*next_v
    assert len(set(edges))==len(edges)
    for e in edges:
        assert 1<=len(e)<=7 and len(e)==len(set(e))
        for v in e:degrees[v]+=1
    if complete:
        assert min(degrees)>=b and all(x==b for x in degrees[core:])
        tick("full_uniform_degree_checked_vertices",len(degrees))
    tick("literal_physical_uniform_edges",len(edges))
    tick("literal_physical_uniform_pins",sum(map(len,edges)))
    # First filler prefixes; then an interleaving preserving the required logic
    # cutoff ranks. Late filler and all private-only edges interleave randomly.
    early=[e for a,c in fillers for e in a]
    rng.shuffle(early)
    mid=[logic[i,t][k] for k in range(M) for i in range(h) for t in (0,1)]
    tail=[e for a,c in fillers for e in c]+dummy
    rng.shuffle(tail)
    buckets=[[] for _ in range(len(mid)+1)]
    for e in tail:buckets[rng.randrange(len(buckets))].append(e)
    order=early[:]
    for j,e in enumerate(mid):
        order.extend(buckets[j]);order.append(e)
    order.extend(buckets[-1])
    pos=[0]*len(edges)
    assert len(order)==len(edges) and len(set(order))==len(edges)
    for k,e in enumerate(order):pos[e]=k
    # Check actual subsets and rank-separation event after all interleavings.
    for ix,(w,K) in enumerate(targets):
        first,late=fillers[ix]
        group=sorted(first+late,key=pos.__getitem__)
        assert set(group[:b])==set(first)
        assert sum(w in edges[e] for e in first)==pads[w]
        assert max(pos[e] for e in first)<min(pos[logic[i,t][q[i]-5*D-1]]
                                               for i in range(h) for t in (0,1))
        tick("actual_uniform_filler_rank_events")
    for i in range(h-1):
        assert max(pos[logic[i,t][q[i]+L+D-1]] for t in (0,1))<min(
                   pos[logic[i+1,t][q[i+1]-5*D-1]] for t in (0,1))
        tick("actual_uniform_logic_rank_events")
    z=vals(gates)
    pred={}
    witness=set(early)|set(dummy)
    for i in range(h):
        for t in (0,1):
            residual=b-pads[V(i,t)]-sum(pred[j,s] for j in preds[i] for s in (0,1))
            C=b-pads[A(i,t)]
            count=min(C,residual)
            pred[i,t]=count
            assert 0<count<M
            if z[i]:
                assert q[i]+L-D<=count<=q[i]+L+D
            else:
                assert q[i]-5*D<=count<=q[i]+5*D
            assert (2*count>2*q[i]+L)==bool(z[i])
            witness.update(logic[i,t][:count])
            tick("actual_robust_gate_count_and_bit")
    load=[0]*next_v
    for e in witness:
        for v in edges[e]:load[v]+=1
    assert max(load)<=b
    prev=[0]*next_v
    seq=set()
    for e in order:
        can=all(prev[v]<b for v in edges[e])
        assert can==(e in witness)
        if can:
            seq.add(e)
            for v in edges[e]:prev[v]+=1
        else:
            assert any(prev[v]==b for v in edges[e])
    assert seq==witness and prev==load and set(dummy)<=seq
    tick("uniform_exact_physical_greedy_and_certificate_checks",len(order))
    return {"h":h,"D":D,"L":L,"seed":seed,"common_b":b,"M":M,
            "degree_completion":complete,"genuine_edges":genuine,
            "all_edges":len(edges),"minimum_degree":min(degrees),
            "pins":sum(map(len,edges)),
            "decoded":z,"counts":[[pred[i,t] for t in (0,1)] for i in range(h)]}

cases=[]
for a,c in itertools.product((0,1),repeat=2):
    gates=[("const",(a,)),("const",(c,)),("nand",(0,1))]
    cases.append(physical_case(gates,0,1,100+2*a+c,True))
    cases.append(physical_case(gates,1,16,200+2*a+c,False))
multi=[("const",(0,)),("const",(1,)),("nand",(0,1)),("not",(0,)),
       ("nand",(2,3)),("not",(4,)),("nand",(2,5))]
cases.append(physical_case(multi,1,16,719,False))
# Exhaustive integer perturbations of each robust gate, including every bit pair.
for p in (1,2):
    for bits in itertools.product((0,1),repeat=p):
        intervals=[]
        for x in bits:
            intervals.extend([range(15,18) if x else range(-5,6)]*2)
        for signals in itertools.product(*intervals):
            for eb,ec in itertools.product((-1,0,1),repeat=2):
                count=min(16+ec,2*p*16+eb-sum(signals))
                if all(bits):
                    assert -5<=count<=5
                else:
                    assert 15<=count<=17
                tick("exhaustive_robust_integer_gate_cases")
for h in range(1,21):
    for d in (1,2,4,8):
        b=2**24*(h+1)**2*d;D=2**12*(h+1)*d;L=64*D;M=b//16
        q=[M//4+i*M//(2*(h+1)) for i in range(1,h+1)]
        assert D*D==b*d and M==256*(h+1)*D
        assert b//8>=2*d and M//8-5*D>=59*D
        for i,n in enumerate(q):
            assert 1<=n-5*D<n+L+D<M and 5*n+4*L<b//2
            if i+1<h:
                assert q[i+1]-n==2*L and n+L+D<q[i+1]-5*D
                sep=n+3*L//2
                assert sep-(n+L+D)==31*D
                assert q[i+1]-5*D-sep==27*D
            tick("exact_theorem_scale_inequalities")
print(json.dumps({"counts":counts,"cases":cases},sort_keys=True,indent=2))
