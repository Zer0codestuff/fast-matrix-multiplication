#!/usr/bin/env python3
"""Exact finite controls for terminal-label cut nogoods and domain replay."""
from itertools import combinations, product
from collections import Counter, defaultdict
from math import comb
import json

C = (0, 1, 2)
COUNTS = Counter()


def graph(n, edges):
    g = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v
        g[u].add(v)
        g[v].add(u)
    return g


def bipartition(h):
    p = {}
    for v in h:
        if v in p:
            continue
        p[v] = 0
        stack = [v]
        while stack:
            w = stack.pop()
            for z in h[w]:
                if z in p:
                    if p[z] == p[w]:
                        return None
                else:
                    p[z] = 1-p[w]
                    stack.append(z)
    return p


def pair_certificate(h, labels):
    p = bipartition(h)
    if p is None:
        return ('odd', {})
    ee = sorted((x, y) for x in h if p[x] == 0 and len(h[x]) >= 2 for y in h[x] if len(h[y]) >= 2)
    # The existence proof guarantees a common surviving component for some pair;
    # simply enumerate candidates, never find or optimize a separating cut.
    for (x,y), (z,w) in combinations(ee, 2):
        special = (x,y,z,w)
        S = set(labels[a] for a in special)
        if len(S) != 4:
            continue
        if any(not any(labels[b] not in S for b in h[a]) for a in special):
            continue
        remain = {v for v in h if labels[v] not in S}
        unseen = set(remain)
        while unseen:
            r = min(unseen)
            seen = {r}
            unseen.remove(r)
            stack = [r]
            while stack:
                for b in h[stack.pop()]:
                    if b in unseen:
                        unseen.remove(b)
                        seen.add(b)
                        stack.append(b)
            if all(h[a] & seen for a in special):
                c = dict(zip((labels[a] for a in special),(1,2,2,1)))
                # Independently inspect both possible orientations on actual
                # baseline adjacency, checking forced marked endpoint zeros.
                for flip in (0,1):
                    base = {a:1+(p[a]^flip) for a in seen}
                    assert all(c.get(labels[a],0)==0 for a in seen)
                    assert all(base[a]!=base[b] for a in seen for b in h[a]&seen)
                    allowed = [set(C)-{c[labels[a]]}-{base[b] for b in h[a]&seen} for a in special]
                    assert any(allowed[i] == {0} and allowed[i+1] == {0} for i in (0,2))
                    COUNTS['orientation_certificates'] += 1
                return ('cut',c)
    return None


def rounded_label_graph(opts, records):
    fixed = {v:ls[0] for v,ls in opts.items() if len(ls)==1}
    incident = defaultdict(list)
    for rec in records:
        _,x,y,_=rec
        incident[x].append(rec)
        incident[y].append(rec)
    def p2(x,u):
        return 2*int(fixed[x]==u) if x in fixed else (1 if u in opts[x] else 0)
    def score(rec):
        u,x,y,v=rec
        return p2(x,u)*p2(y,v)
    initial = sum(map(score,records))
    assert initial >= len(records)
    for x in sorted(opts):
        if x in fixed:
            continue
        old = sum(map(score, incident[x]))
        best = None
        for a in opts[x]:
            fixed[x]=a
            now = sum(map(score,incident[x]))
            if best is None or now > best[0]:
                best=(now,a)
        fixed[x]=best[1]
        assert best[0] >= old
        COUNTS['integer_label_choices'] += 1
    retained = [(x,y) for u,x,y,v in records if fixed[x]==u and fixed[y]==v]
    assert 4*len(retained)>=initial
    h = {x:set() for x in opts}
    pairs=set()
    for x,y in retained:
        pair=tuple(sorted((fixed[x],fixed[y])))
        assert fixed[x]!=fixed[y] and pair not in pairs and y not in h[x]
        pairs.add(pair)
        h[x].add(y); h[y].add(x)
        COUNTS['original_retained_label_pairs'] += 1
    assert all(len({fixed[y] for y in h[x]})==len(h[x]) for x in h)
    COUNTS['terminal_paths'] += len(records)
    return h,fixed


def oracle(g,S):
    S=tuple(sorted(S)); ss=set(S)
    if any(v in g[u] for u,v in combinations(S,2)):
        return ('internal',tuple(0 for _ in S))
    opts={x:tuple(sorted(g[x]&ss)) for x in range(len(g)) if x not in ss and g[x]&ss}
    for x,ls in opts.items():
        if len(ls)>=3:
            c=dict(zip(ls[:3],C))
            return ('triple',tuple(c.get(u,0) for u in S))
    rec=[]; common=0
    for u,v in combinations(S,2):
        if g[u]&g[v]:
            common+=1; continue
        for x in sorted(g[u]):
            yy=g[x]&g[v]
            if yy:
                y=min(yy); break
        else:
            raise AssertionError('diameter promise failed on a terminal pair')
        assert x not in ss and y not in ss and x!=y and x in g[u] and y in g[v] and y in g[x]
        rec.append((u,x,y,v))
    assert common<=len(g)
    h,label=rounded_label_graph(opts,rec)
    found=pair_certificate(h,label)
    if found is None:
        assert sum(map(len,h.values()))//2<=4*len(g)*(len(g)-1).bit_length()
        return None
    kind,c=found
    return kind,tuple(c.get(u,0) for u in S)


def diam3(g):
    n=len(g)
    for u in range(n):
        r={u}|g[u]
        for _ in range(2):
            r |= set().union(*(g[x] for x in r))
        if len(r)!=n:
            return False
    return True


def coloring_code(n,ee):
    return [w for w in product(C,repeat=n) if all(w[u]!=w[v] for u,v in ee)]


def replay(n,l,table,code):
    initial=sum(comb(n,k) for k in range(l)); K=0
    while 3**(K+1)<=initial*2**(K+1):
        K+=1
    def phi(W,U):
        return sum(comb(len(U),k) for k in range(min(l-1,len(U))+1))-sum(len(T)<l for T in W)
    boxes=[]
    for a in (frozenset(t) for k in range(min(n,K)+1) for t in combinations(range(n),k)):
        W=dict(table); U=tuple(range(n)); side=[]
        for i in range(n):
            P={T:v for T,v in W.items() if i not in T}
            slices=[dict(P) for _ in C]
            for T,w in W.items():
                if i not in T:
                    continue
                j=T.index(i); T1=T[:j]+T[j+1:]
                slices[w[j]].setdefault(T1,w[:j]+w[j+1:])
            U1=U[1:]; vals=[phi(Q,U1) for Q in slices]
            assert sum(vals)<=2*phi(W,U)
            b=min(C,key=lambda k:vals[k])
            if i in a:
                W=slices[b]; side.append((b,))
            else:
                W=P; side.append(tuple(c for c in C if c!=b))
            U=U1; COUNTS['domain_replay_slice_guards']+=1
        boxes.append(tuple(side))
    for w in product(C,repeat=n):
        hits=sum(all(x in q for x,q in zip(w,B)) for B in boxes)
        assert hits<=1
        assert hits==1 or w not in code
        COUNTS['domain_replay_coverage_and_disjointness']+=1
    COUNTS['domain_replay_instances']+=1


def small_controls():
    for n in range(2,6):
        pairs=list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            ee=[e for i,e in enumerate(pairs) if (mask>>i)&1]
            g=graph(n,ee)
            if not diam3(g):
                continue
            code=coloring_code(n,ee)
            COUNTS['all_small_diameter3_graphs']+=1
            for s in range(2,n+1):
                T={}; complete=True
                for S in combinations(range(n),s):
                    found=oracle(g,S)
                    observed={tuple(w[i] for i in S) for w in code}
                    if found:
                        kind,val=found
                        assert val not in observed
                        COUNTS['small_nogood_'+kind]+=1
                    else:
                        val=next((v for v in product(C,repeat=s) if v not in observed),None)
                    if val is None:
                        complete=False
                    else:
                        T[S]=val
                    COUNTS['small_graph_terminal_sets']+=1
                if complete and n<=4:
                    replay(n,s,T,code)


def synthetic_controls():
    # Actual diameter-three half graph with terminal triangles: u_i adjacent
    # to a_i,b_i; a_i adjacent to b_j iff i<=j. Every terminal pair i<j
    # has the literal witness u_i-a_i-b_j-u_j. All possible endpoints
    # are checked through the elementary diameter promise for small fixtures.
    for s in (8,12,24,48):
        n=3*s; U=tuple(range(s))
        ee=[e for i in U for e in ((i,s+i),(i,2*s+i))]
        ee.extend((s+i,2*s+j) for i in U for j in range(i,s))
        g=graph(n,ee); assert diam3(g)
        ans=oracle(g,U)
        assert ans and ans[0]=='cut'
        COUNTS['actual_half_graphs']+=1
    # Dense witness graphs beyond the quantitative cut threshold, including
    # an actual terminal-witness rounding ledger with all label options fixed.
    for m in (128,192):
        h={i:set() for i in range(2*m)}
        for x in range(m):
            for y in range(m,2*m):
                h[x].add(y);h[y].add(x)
        assert m*m>4*2*m*(2*m-1).bit_length()
        cert=pair_certificate(h,{i:i for i in h})
        assert cert and cert[0]=='cut'
        COUNTS['strict_density_edges']+=m*m
    # Exact threshold witness from the same half-graph family (construct the
    # actual selected edge list and label rounder, not the irrelevant dense
    # ambient graph). The diameter argument for this family is elementary:
    # same-side vertices share the extreme opposite neighbor, reverse-side
    # pairs use a 3-edge path, and terminal-to-vertex pairs have length <=3.
    s=1536; n=3*s; L=(n-1).bit_length()
    assert comb(s,2)>n+16*n*L
    opts={s+i:(i,) for i in range(s)}|{2*s+i:(i,) for i in range(s)}
    rec=[(i,s+i,2*s+j,j) for i,j in combinations(range(s),2)]
    h,lab=rounded_label_graph(opts,rec)
    assert sum(map(len,h.values()))//2>4*n*L
    cert=pair_certificate(h,lab); assert cert and cert[0]=='cut'
    COUNTS['full_threshold_half_graph']+=1


def label_controls():
    # Explicit two-option labels in a terminal graph: every record is a
    # distinct unordered pair and exactly matches its endpoint options.
    opts={0:(0,1),1:(1,2),2:(2,3),3:(0,3)}
    allrec=[(u,x,y,v) for x,y in combinations(opts,2) for u in opts[x] for v in opts[y] if u<v]
    for pairs in combinations(list(combinations(range(4),2)),4):
        choices=[[r for r in allrec if (r[0],r[3])==p] for p in pairs]
        for records in product(*choices):
            h,label=rounded_label_graph(opts,records)
            # Recompute retained witnesses from the literal labels.
            assert sum(map(len,h.values()))//2==sum(label[x]==u and label[y]==v for u,x,y,v in records)
            COUNTS['two_choice_exact_rounding_instances']+=1
    # Odd cycle uses three distinct labels and at most one edge per pair.
    hh={0:{1,2},1:{0,2},2:{0,1}}
    assert pair_certificate(hh,{i:i for i in hh})==('odd',{})
    COUNTS['explicit_odd_witness']+=1


if __name__=='__main__':
    small_controls(); label_controls(); synthetic_controls()
    print(json.dumps({'checks':dict(sorted(COUNTS.items())), 'total':sum(COUNTS.values())},sort_keys=True,indent=2))
