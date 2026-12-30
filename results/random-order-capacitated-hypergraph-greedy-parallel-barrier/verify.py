#!/usr/bin/env python3
"""Exact finite physical controls; not a statistical, complexity or hardware test."""
import itertools
import json
import random
from fractions import Fraction

counts = {}
def tick(key, value=1):
    counts[key] = counts.get(key, 0) + value

def bit_values(gates):
    z = []
    for t, args in gates:
        if t == "const":
            z.append(args[0])
        elif t == "not":
            z.append(1-z[args[0]])
        else:
            assert t == "nand" and len(set(args)) == 2
            z.append(1-z[args[0]]*z[args[1]])
    return z

def physical(gates, q, M, rank=5):
    h = len(gates)
    pred = [() if t == "const" else tuple(a) for t, a in gates]
    succ = [[] for _ in gates]
    for i, pp in enumerate(pred):
        assert len(pp) == len(set(pp)) <= 2
        for j in pp:
            assert 0 <= j < i
            succ[j].append(i)
    assert all(len(s) <= 2 for s in succ)
    caps = []
    for i, (t, a) in enumerate(gates):
        B = q[i]+a[0] if t == "const" else q[i]+sum(q[j] for j in pred[i])+len(pred[i])
        caps.extend([B, q[i]+1])
    edges = []
    for i in range(h):
        common = (2*i, 2*i+1, *(2*j for j in succ[i]))
        assert 1 <= rank-len(common)
        for k in range(M):
            private = tuple(range(len(caps), len(caps)+rank-len(common)))
            caps.extend([1 for _ in private])
            edges.append(common+private)
    assert len(set(edges)) == h*M
    degrees = [0]*len(caps)
    for e in edges:
        assert len(e) == len(set(e)) == rank
        for v in e:
            degrees[v] += 1
    assert all(1 <= b <= d for b,d in zip(caps,degrees))
    tick("physical_vertices_checked", len(caps))
    tick("physical_edges_checked", len(edges))
    tick("physical_pins_checked", len(edges)*rank)
    return edges,caps

def seq(edges,caps,order):
    left = list(caps)
    ans = set()
    for e in order:
        if all(left[v]>0 for v in edges[e]):
            ans.add(e)
            for v in edges[e]:
                left[v]-=1
    return ans

def certify(edges,caps,order,out):
    expected_load=[0]*len(caps)
    for e in out:
        for v in edges[e]:
            expected_load[v]+=1
    assert all(a<=b for a,b in zip(expected_load,caps))
    prev=[0]*len(caps)
    for e in order:
        if e in out:
            assert all(prev[v]<caps[v] for v in edges[e])
            for v in edges[e]:
                prev[v]+=1
        else:
            assert any(prev[v]==caps[v] for v in edges[e])
    tick("exact_earlier_saturation_edge_checks", len(order))

def prefixes(order,h,M):
    groups=[[] for _ in range(h)]
    pos=[0]*len(order)
    for i,e in enumerate(order):
        groups[e//M].append(e)
        pos[e]=i
    return groups,pos

def event(groups,pos,q):
    # q_i+1'st (zero-index q_i), q_{i+1}'th (zero-index q_{i+1}-1).
    return all(pos[groups[i][q[i]]]<pos[groups[i+1][q[i+1]-1]]
               for i in range(len(q)-1))

def chain_event(groups,pos,q,caps):
    h=len(q)
    if not event(groups,pos,q):
        return False
    for i in range(1,h):
        merged=sorted(groups[i-1]+groups[i],key=pos.__getitem__)
        T=pos[merged[caps[2*i]-1]]
        if not (pos[groups[i-1][q[i-1]]]<T<pos[groups[i][q[i]-1]]):
            return False
    return True

def batch(edges,caps,order,M,chain=False,q=None):
    h=len(order)//M
    alive=list(order)
    left=list(caps)
    out=set()
    rounds=0
    base=None
    root_sizes=[]
    while alive:
        seen=[0]*len(caps)
        roots=[]
        for e in alive:
            yes=True
            for v in edges[e]:
                seen[v]+=1
                if seen[v]>left[v]:
                    yes=False
            if yes:
                roots.append(e)
        assert roots
        rootsset=set(roots)
        for e in roots:
            assert e not in out
            out.add(e)
            for v in edges[e]:
                left[v]-=1
                assert left[v]>=0
        alive=[e for e in alive if e not in rootsset and
               all(left[v]>0 for v in edges[e])]
        rounds+=1
        root_sizes.append(len(roots))
        tick("batch_physical_root_commits",len(roots))
        if chain:
            state=[(frozenset(e for e in alive if e//M==i),
                    frozenset(e for e in out if e//M==i)) for i in range(h)]
            if rounds==1:
                base=state
                A=[len(z[1]) for z in base]
                assert A[0]==q[0] and not base[0][0]
                for i in range(1,h):
                    assert A[i]<q[i] and len(base[i][0])==M-A[i]
                    assert left[2*i]>0 and left[2*i+1]>0
                tick("chain_first_round_group_checks",h)
            # theorem uses one-based group indices >= 2r
            for i in range(2*rounds-1,h):
                assert state[i]==base[i]
                tick("literal_stalled_tail_group_states")
    if chain:
        assert rounds>=h//2+1
        tick("chain_round_lower_checks")
    return out,rounds,root_sizes

def exact_case(gates,q,M,edges,caps,order,run_batch=True,chain=False):
    h=len(gates)
    groups,pos=prefixes(order,h,M)
    incl=event(groups,pos,q)
    tick("actual_order_cases")
    out=seq(edges,caps,order)
    if incl:
        tick("certified_priority_order_cases")
        vals=bit_values(gates)
        predicted={e for i,z in enumerate(vals) for e in groups[i][:q[i]+z]}
        assert out==predicted
        certify(edges,caps,order,predicted)
        for i,v in enumerate(vals):
            c=q[i]+v
            incoming=0 if gates[i][0]=="const" else sum(q[j]+vals[j] for j in gates[i][1])
            assert c==min(caps[2*i+1],caps[2*i]-incoming)
            tick("exact_gate_count_checks")
        if run_batch:
            physical_chain=chain and chain_event(groups,pos,q,caps)
            if physical_chain:
                tick("chain_initial_cutoff_checks",h-1)
            ans,rounds,rs=batch(edges,caps,order,M,physical_chain,q)
            assert ans==out
            tick("batch_seq_edge_identity_checks", len(order))
            return incl,physical_chain,rounds,rs
    return incl,False,None,None

def words(h,M):
    cnt=[0]*h
    cur=[]
    def visit():
        if len(cur)==h*M:
            yield tuple(cur)
            return
        for i in range(h):
            if cnt[i]<M:
                e=i*M+cnt[i]
                cnt[i]+=1
                cur.append(e)
                yield from visit()
                cur.pop()
                cnt[i]-=1
    yield from visit()

def chain(h):
    return [("const",(0,))]+[("not",(i-1,)) for i in range(1,h)]

small=[]
for bit in (0,1):
    for typ in ("const","not"):
        gates=[("const",(bit,)),(typ,(1-bit,) if typ=="const" else (0,))]
        q=[1,3]; M=5
        e,c=physical(gates,q,M)
        num=good=0
        for p in words(len(gates),M):
            num+=1
            good+=exact_case(gates,q,M,e,c,p)[0]
        small.append({"gates":gates,"q":q,"M":M,"orders":num,"certified":good})
# Boundary-size exhaustive tests: q_last+1=M permits a completely selected group.
for a,b in itertools.product((0,1),repeat=2):
    gates=[("const",(a,)),("const",(b,)),("nand",(0,1))]
    q=[1,2,3]; M=4
    e,c=physical(gates,q,M)
    num=good=0
    for p in words(3,M):
        num+=1
        good+=exact_case(gates,q,M,e,c,p)[0]
    small.append({"gates":gates,"q":q,"M":M,"orders":num,"certified":good})
large=[]
multi=[("const",(0,)),("const",(1,)),("nand",(0,1)),("not",(0,)),
       ("nand",(2,3)),("not",(4,)),("nand",(2,5))]
for gates in (multi,chain(3),chain(8),chain(16),chain(32)):
    h=len(gates)
    M=8*(h+1)
    q=[8*(i+1) for i in range(h)]
    ischain=gates!=multi
    e,c=physical(gates,q,M,4 if ischain else 5)
    order=[i*M+k for k in range(M) for i in range(h)]
    res=exact_case(gates,q,M,e,c,order,chain=ischain)
    assert res[0] and (not ischain or res[1])
    large.append({"kind":"round_robin","h":h,"M":M,"chain":ischain,
                  "certified":res[0],"chain_cutoffs":res[1],"rounds":res[2],
                  "root_sizes":res[3]})
for h in (3,5,8):
    M=64*(h+1)**2
    q=[(i+1)*M//(h+1) for i in range(h)]
    gates=multi if h==len(multi) else chain(h)
    e,c=physical(gates,q,M,4)
    for seed in (17,983):
        order=list(range(h*M))
        random.Random(seed).shuffle(order)
        res=exact_case(gates,q,M,e,c,order,chain=True)
        assert res[0] and res[1]
        large.append({"kind":"seeded_permutation","h":h,"M":M,"seed":seed,
                      "certified":res[0],"chain_cutoffs":res[1],"rounds":res[2],
                      "root_sizes":res[3]})
for h in range(1,21):
    for d in (1,2,4,8):
        M=256*(h+1)**2*d
        eta=Fraction(1,8*(h+1))
        assert 2*M*eta*eta==8*d
        assert 4*M*eta*eta==16*d
        for i in range(1,h+1):
            t=Fraction(i,h+1)
            q=M*t
            assert q.denominator==1 and 1<=q<q+1<M
            if i<h:
                assert t+eta<Fraction(i+1,h+1)-eta
            if i>=2:
                s=(Fraction(i-1,h+1)+t)/2
                assert Fraction(i-1,h+1)+eta<s-eta<s+eta<t-eta
            tick("exact_quantile_window_arithmetic_checks")
print(json.dumps({"counts":counts,"exhaustive":small,"larger":large},sort_keys=True,indent=2))
