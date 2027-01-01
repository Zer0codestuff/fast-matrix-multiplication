#!/usr/bin/env python3
import json
from collections import Counter

checks = Counter()

def check(x, kind):
    if not x:
        raise ValueError(kind)
    checks[kind] += 1

def verify_fixture(d, labels, pairs, suffix_parts):
    n = len(labels)
    check(n % 2 == 0 and len(suffix_parts) == n, 'fixture-size')
    all_ports = {(i, j) for i in range(n) for j in range(d+1)}
    used = set()
    loops = [0]*n
    forward = [0]*n
    backward = [0]*n
    for a, b in pairs:
        check(a != b and a in all_ports and b in all_ports and a not in used and b not in used, 'ridge-pair-coverage')
        used.update((a,b))
        i,j = a; u,w = b
        check(Counter(labels[i][:j]+labels[i][j+1:]) == Counter(labels[u][:w]+labels[u][w+1:]), 'ridge-label-multiplicity')
        if i == u: loops[i] += 1
        else:
            forward[min(i,u)] += 1
            backward[max(i,u)] += 1
    check(used == all_ports, 'all-ridges-used')
    seen=set(); g=[]; touched=[]
    for i, lab in enumerate(labels):
        fresh=set(lab)-seen; seen.update(lab)
        intro=i>0 and bool(fresh); g.append(int(intro))
        if i>0: check(backward[i]>=1, 'connected-prefix')
        if intro:
            check(len(fresh)==1 and lab.count(next(iter(fresh)))==1 and backward[i]==1, 'first-appearance')
        parts = suffix_parts[i]
        flat = [x for part in parts for x in part]
        check(sorted(flat)==list(range(i+1,n)), 'suffix-certificate-partition')
        owner={x:k for k,part in enumerate(parts) for x in part}
        crossing=Counter(); internal=Counter()
        for (u,p),(w,r) in pairs:
            if u>i and w>i and u!=w:
                check(owner[u]==owner[w], 'suffix-no-cross-part')
                internal[owner[u]] += 1
            if u==i and w>i: crossing[owner[w]]+=1
            if w==i and u>i: crossing[owner[u]]+=1
        # All supplied non-loop suffix parts are trees except the n=2 pillow,
        # whose suffix parts are singleton. The known internal tree structure
        # is checked by one distinct parent incidence at every non-root node.
        for k,part in enumerate(parts):
            check(internal[k]==len(part)-1, 'suffix-tree-size')
            if len(part)>1:
                child=Counter(max(u,w) for (u,p),(w,r) in pairs if u!=w and u in part and w in part)
                check(child==Counter({x:1 for x in part if x!=min(part)}), 'suffix-parent-certificate')
        t=len(crossing); touched.append(t)
        check(sum(crossing.values())==forward[i] and t<=forward[i], 'touched-bound')
        if intro:
            check(all(val%2==0 for val in crossing.values()) and 2*t<=forward[i], 'fresh-even-component-count')
    G=sum(g); B=n-G; Lb=sum(l for l,a in zip(loops,g) if not a)
    check(sum(touched)==n-1, 'reverse-component-identity')
    S=sum(q//2-t if a else q-t for a,q,t in zip(g,forward,touched))
    k=len(set(labels[0])); v=len(seen)
    check(S>=0 and v==k+G, 'count-labels-and-slack')
    check(d*G==(d-1)*n+2-2*Lb-2*S, 'exact-introduction-deficit')
    check(d*v==(d-1)*n+2+d*k-2*Lb-2*S, 'exact-vertex-deficit')
    check(d*v<=(d-1)*n+2+d*(d+1), 'universal-bound')
    if not any(loops): check(2*d*v<=(d+1)*n+2*d*(d+1), 'loopless-bound')
    checks['fixtures']+=1

for d in range(2,18,2):
    # Pillow: exactly the same d+1 labels, identity ridge pairings.
    verify_fixture(d,[tuple(range(d+1))]*2,[((0,j),(1,j)) for j in range(d+1)], [[[1]],[]])
    # Folded snapped pair: even pairs of boundary labels, two private apices.
    base=tuple(j//2 for j in range(d))
    labs=[base+(d,),base+(d+1,)]
    ps=[((0,d),(1,d))]+[((u,j),(u,j+1)) for u in range(2) for j in range(0,d,2)]
    verify_fixture(d,labs,ps,[[[1]],[]])
    # Literal tree-type incidence witnesses: core path of h nodes, all core
    # corners labeled 0; each core has total nonloop degree d+1. Attach
    # one folded leaf for each remaining ridge, with one distinct label.
    for h in range(1,8):
        labs=[(0,)*(d+1) for _ in range(h)]
        ps=[]; nextport=[0]*h; attached=[]
        for i in range(h-1):
            ps.append(((i,nextport[i]),(i+1,nextport[i+1])))
            nextport[i]+=1; nextport[i+1]+=1
        for i in range(h):
            while nextport[i]<=d:
                u=len(labs); attached.append(i); labs.append((0,)*d+(u,))
                ps.append(((i,nextport[i]),(u,d))); nextport[i]+=1
                ps.extend(((u,j),(u,j+1)) for j in range(0,d,2))
        n=len(labs); parts=[]
        for i in range(n):
            if i<h:
                later_core=list(range(i+1,h)); isolated=[]
                for j,p in enumerate(attached,h):
                    if p>i: later_core.append(j)
                    else: isolated.append([j])
                parts.append(([later_core] if later_core else [])+isolated)
            else: parts.append([[j] for j in range(i+1,n)])
        verify_fixture(d,labs,ps,parts)
        k=h-1; v=1+len(attached)
        check(n==d+2+d*k and v==d+2+(d-1)*k and d*v==(d-1)*n+d+2, 'prior-sharpness-arithmetic')

# Exact independent aggregate controls: no graph construction or numerical search.
for d in range(2,34,2):
    for n in range(2,102,2):
        for G in range(n):
            target=(d-1)*n+2-d*G
            if target<0 or target%2: continue
            for lb in range(min(target//2,d+3)+1):
                S=target//2-lb
                for k in (1,d//2+1,d+1):
                    check(d*(G+k)==(d-1)*n+2+d*k-2*lb-2*S, 'aggregate-exact-ledger')
                    check(d*(G+k)<=(d-1)*n+2+d*(d+1), 'aggregate-upper')
                    check(2*(lb+S)<=2+d*(d+1)+max(0,(d-1)*n-d*(G+k)), 'aggregate-slack-bound')
for d in range(2,102,2):
    for k in range(1000):
        n=d+2+d*k; v=d+2+(d-1)*k
        check(d*v==(d-1)*n+d+2, 'full-d-sharpness-arithmetic')
print(json.dumps(dict(sorted(checks.items())),indent=2,sort_keys=True))
