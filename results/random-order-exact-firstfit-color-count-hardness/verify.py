#!/usr/bin/env python3
"""Exact physical FirstFit controls; standard Python, no dependencies."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import hashlib, json, random

rng = random.Random(202612291816)
counts = Counter()
digest = hashlib.sha256()

def check(a,b,label):
    assert a==b, (label,a,b)
    counts[label]+=1

def physical(h,M,q,wires,rep):
    H=h+1
    decoys=[[(0,i,j) for j in range(q[i])] for i in range(H)]
    signal=(1,-1,0)
    fallbacks=[[(2,i,j) for j in range(M if i<h else M-q[i]-1)] for i in range(H)]
    flatD=sum(decoys,[]); flatF=sum(fallbacks,[])
    parts=flatD+[signal]+flatF
    P=len(parts)
    vertices=[]; groups={}
    for label in parts:
        groups[label]=list(range(len(vertices),len(vertices)+rep))
        vertices.extend([label]*rep)
    modules=[]
    for i in range(H):
        modules.append(list(range(len(vertices),len(vertices)+M)))
        vertices.extend([(3,i,0)]*M)
    original_wires={tuple(sorted(e)) for e in wires}
    original_wires.add((h-1,h))
    adj=[set() for _ in vertices]
    for u,v in combinations(range(len(vertices)),2):
        a,b=vertices[u],vertices[v]
        if a[0]<3 and b[0]<3:
            edge=(a!=b)
        elif a[0]==3 and b[0]==3:
            edge=(a[1]==b[1] or tuple(sorted((a[1],b[1]))) in original_wires)
        else:
            if a[0]==3: a,b=b,a
            i=b[1]
            edge=(a!=signal and a not in decoys[i] and a not in fallbacks[i])
        if edge: adj[u].add(v); adj[v].add(u)
    labels={p:i+1 for i,p in enumerate(parts)}
    opt=[0]*len(vertices)
    for p in parts:
        for v in groups[p]: opt[v]=labels[p]
    for i in range(H):
        allow=fallbacks[i] if i<h else decoys[i]+[signal]+fallbacks[i]
        check(len(allow),M,'optimal_module_size')
        for v,p in zip(modules[i],allow): opt[v]=labels[p]
    check(set(opt),set(range(1,P+1)),'optimum_palette_count')
    for u,ns in enumerate(adj):
        for v in ns:
            if u<v: check(opt[u]!=opt[v],True,'physical_optimum_edge')
    for a,b in combinations(parts,2):
        check(groups[b][0] in adj[groups[a][0]],True,'physical_clique_certificate')
    return (P,len(flatD)+1,vertices,groups,modules,adj,flatD,signal,flatF,original_wires,q)

def greedy(adj,order):
    col=[0]*len(adj)
    for v in order:
        forbidden={col[u] for u in adj[v] if col[u]}
        x=1
        while x in forbidden: x+=1
        col[v]=x
    return col

def model(label_order,q,wires):
    pos=[0]*len(q); clock=[None]*len(q)
    for j,i in enumerate(label_order):
        pos[i]+=1
        if pos[i]==q[i]+1: clock[i]=j
    chosen=[False]*len(q)
    for i in sorted(range(len(q)),key=clock.__getitem__):
        chosen[i]=not any(chosen[v] and tuple(sorted((i,v))) in wires for v in range(len(q)))
    topological=all(clock[i]<clock[i+1] for i in range(len(q)-1))
    return chosen,topological

def simulate_good(G,seq,late=False,scramble=False):
    P,c,vertices,groups,modules,adj,D,S,F,wires,q=G
    Ds=D[:]; Fs=F[:]
    if scramble: rng.shuffle(Ds); rng.shuffle(Fs)
    early=[]; remaining=[]
    for p in Ds+[S]+Fs:
        g=groups[p][:]
        if scramble: rng.shuffle(g)
        early.append(g[0]); remaining.extend(g[1:])
    gate_lists=[m[:] for m in modules]
    if scramble:
        for m in gate_lists: rng.shuffle(m)
    gate_order=[gate_lists[i].pop() for i in seq]
    if late:
        rng.shuffle(remaining)
        # Random arbitrary interleaving preserving the actual gate order.
        positions=sorted(rng.sample(range(len(gate_order)+len(remaining)),len(gate_order)))
        where=set(positions); a=iter(gate_order); b=iter(remaining)
        tail=[next(a) if j in where else next(b) for j in range(len(gate_order)+len(remaining))]
    else: tail=remaining+gate_order
    order=early+tail
    check(len(set(order)),len(vertices),'actual_permutation')
    col=greedy(adj,order)
    for k,p in enumerate(Ds+[S]+Fs,1):
        check({col[v] for v in groups[p]},{k},'physical_palette_part')
    predicted,topological=model(seq,q,wires)
    actual=[any(col[v]==c for v in m) for m in modules]
    check(actual,predicted,'actual_signal_vector')
    check(max(col),P+int(not predicted[-1]),'actual_exact_max')
    check(set(col),set(range(1,max(col)+1)),'actual_contiguous_colors')
    for i,m in enumerate(modules):
        arrivals=[v for v in tail if vertices[v]==(3,i,0)]
        decoy_colors={k+1 for k,p in enumerate(Ds) if p[1]==i}
        check([col[v] for v in arrivals[:q[i]]],sorted(decoy_colors),'actual_private_decoy_prefix')
        check(col[arrivals[q[i]]]==c,predicted[i],'literal_signal_arrival')
    if topological:
        cvp=[]
        for i in range(len(modules)-1):
            cvp.append(not any(cvp[j] for j in range(i) if (j,i) in wires))
        check(actual[:-1],cvp,'topological_circuit_vector')
        check(max(col),P+int(cvp[-1]),'topological_circuit_count')
    digest.update(bytes(col))

def interleavings(rem):
    total=sum(rem)
    def go(prefix):
        if len(prefix)==total:
            yield tuple(prefix);return
        for i,k in enumerate(rem):
            if k:
                rem[i]-=1;prefix.append(i)
                yield from go(prefix)
                prefix.pop();rem[i]+=1
    yield from go([])

# All physical group interleavings for H=2,3 with increasing thresholds.
for h in (1,2):
    H=h+1;M=H+1;q=list(range(1,H+1))
    edges=list(combinations(range(h),2))
    for mask in range(1<<len(edges)):
        wires=[e for j,e in enumerate(edges) if (mask>>j)&1]
        G=physical(h,M,q,wires,1)
        for seq in interleavings([M]*H):
            simulate_good(G,seq)

# Full actual vertex permutations, including late false twins and arbitrary
# decoy/fallback label order; random circuit topology, deterministic seed.
for h in range(1,8):
    H=h+1;M=H+2;q=list(range(1,H+1))
    for trial in range(32):
        wires=[]
        for i in range(1,h):
            for j in rng.sample(range(i),rng.randrange(min(i,2)+1)): wires.append((j,i))
        G=physical(h,M,q,wires,2+rng.randrange(2))
        P,c,vertices,groups,modules,adj,D,S,F,_,_=G
        for it in range(5):
            if it==0: seq=[i for i in range(H) for _ in range(M)]
            else:
                seq=[i for i in range(H) for _ in range(M)];rng.shuffle(seq)
            simulate_good(G,seq,True,True)
        for it in range(3):
            order=list(range(len(vertices)));rng.shuffle(order)
            col=greedy(adj,order)
            for p,g in groups.items():check(len({col[v] for v in g}),1,'unconditioned_false_twin')
            check(max(col)<=P+H*M,True,'unconditioned_count_cap')
            check(set(col),set(range(1,max(col)+1)),'unconditioned_contiguous_colors')
            for u,ns in enumerate(adj):
                for v in ns:
                    if u<v: check(col[u]!=col[v],True,'unconditioned_physical_edge')
            digest.update(bytes(v % 256 for v in col))

# Exact symbolic integer guards used in the probability proof (not a
# simulation of the enormous asymptotic graph or its random times).
for h in list(range(1,513))+[1023,2047,4095,65535]:
    H=h+1;L=H+1;M=64*L**4;N0=H*M
    qH=H*M//L
    KD=M*H//2;KF=h*M+M-qH-1;P=KD+1+KF
    R=1024*(P+N0+2)
    check(M%L,0,'clock_integrality')
    check(0<qH<M and M-qH-1>=0,True,'clock_probe_slack')
    check(P<=2*N0,True,'palette_count_bound')
    check(P+N0+2<=256*L**5,True,'polynomial_size_bound')
    check((R*H).bit_length()<=32*L*L,True,'integer_order_failure_guard')
    check((R*R).bit_length()<=R,True,'integer_palette_failure_guard')
    check(Fraction(6*(P+N0),R)<Fraction(1,100),True,'exact_expectation_error_guard')

out={'checks':dict(sorted(counts.items())),'total':sum(counts.values()),'physical_color_stream_sha256':digest.hexdigest(),'seed':202612291816}
print(json.dumps(out,sort_keys=True,indent=2))
