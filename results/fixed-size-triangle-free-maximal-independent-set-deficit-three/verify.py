#!/usr/bin/env python3
"""Check an explicit finite propositional obstruction, not a graph problem solver."""
from itertools import combinations, product
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent

def masks():
    return [p for p in product((2,4,6),(1,4,5),(1,2,3))
            if p[0] | p[1] | p[2] == 7]

def instance(h, mask):
    triples = list(combinations(range(h),3))
    vertices = [(D,r,D[r],frozenset(D[t] for t in range(3) if mask[r] >> t & 1))
                for D in triples for r in range(3)]
    edge_keys = {}
    counts = dict(pair_positions=0, allowed_pair_positions=0,
                  forbidden_pair_positions=0, domination_rows=0,
                  capacity_rows=0, triangle_rows=0, triangle_candidates=0)
    def key(a,b):
        D,r,i,L = a
        E,t,j,P = b
        if D == E or i == j or L & P:
            return 0
        U = sorted(set(D)|set(E))
        w = ''.join(str(int(x in D)+2*int(x in E)) for x in U)
        wr = ''.join(str(2*int(x in D)+int(x in E)) for x in U)
        s = min(f'{w}/{r}{t}', f'{wr}/{t}{r}')
        if s not in edge_keys:
            edge_keys[s] = len(edge_keys)+1
        return edge_keys[s]
    # Build every ordered edge position; verify symmetry and each forbidden test.
    edges = [[key(a,b) for b in vertices] for a in vertices]
    for i,a in enumerate(vertices):
        for j,b in enumerate(vertices):
            counts['pair_positions'] += 1
            assert edges[i][j] == edges[j][i]
            forbidden = a[0]==b[0] or a[2]==b[2] or bool(a[3]&b[3])
            assert bool(edges[i][j]) == (not forbidden)
            counts['forbidden_pair_positions' if forbidden else 'allowed_pair_positions'] += 1
    clauses = {}
    def add(lits):
        c = tuple(sorted(set(x for x in lits if x)))
        assert all(abs(x) <= len(edge_keys) for x in c)
        if not any(-x in c for x in c):
            clauses[c] = None
    for a,(D,r,i,L) in enumerate(vertices):
        for t,E in enumerate(triples):
            if D == E:
                continue
            allowed = [x for x in edges[a][3*t:3*t+3] if x]
            c = len(L-set(E))
            assert 0 <= c <= 2
            if c == 0:
                counts['domination_rows'] += 1
                add(allowed)
            # Every (3-c)-subset of allowed positions is forbidden entirely true.
            # Positions, rather than distinct variables, are selected here.
            for positions in combinations(allowed,3-c):
                counts['capacity_rows'] += 1
                add(-x for x in positions)
    for a,b,c in combinations(range(len(vertices)),3):
        counts['triangle_candidates'] += 1
        u,v,w = edges[a][b], edges[a][c], edges[b][c]
        if u and v and w:
            counts['triangle_rows'] += 1
            add((-u,-v,-w))
    return edge_keys, tuple(clauses), counts

def propagate(clauses, values, stats):
    """Return True iff exhaustive unit propagation encounters a conflict."""
    while True:
        changed = False
        for c in clauses:
            stats['clause_visits'] += 1
            unknown = []
            satisfied = False
            for l in c:
                stats['literal_visits'] += 1
                v = values[abs(l)]
                if v == (1 if l>0 else -1):
                    satisfied = True
                    break
                if v == 0:
                    unknown.append(l)
            if satisfied:
                continue
            if not unknown:
                return True
            if len(unknown) == 1:
                l = unknown[0]
                assert values[abs(l)] == 0
                values[abs(l)] = 1 if l>0 else -1
                stats['forced_assignments'] += 1
                changed = True
        if not changed:
            return False

def verify_case(item):
    mask = tuple(item['mask'])
    h = item['indices']
    assert h == (6 if mask in ((2,4,1),(4,1,2)) else 4)
    keys, clauses, stats = instance(h, mask)
    assert len(keys) == item['variables']
    assert len(clauses) == item['clauses']
    stats.update(nodes=0, leaves=0, branches=0, forced_assignments=0,
                 clause_visits=0, literal_visits=0)
    def visit(tree, values):
        stats['nodes'] += 1
        conflict = propagate(clauses, values, stats)
        if tree is None:
            stats['leaves'] += 1
            assert conflict
            return
        assert not conflict and isinstance(tree,list) and len(tree)==3
        name, left, right = tree
        v = keys[name]
        assert values[v] == 0
        stats['branches'] += 1
        no = values.copy()
        yes = values.copy()
        no[v] = -1
        yes[v] = 1
        visit(left,no)
        visit(right,yes)
    visit(item['tree'],[0]*(len(keys)+1))
    assert stats['nodes'] == item['nodes']
    assert stats['leaves'] == stats['branches']+1
    assert stats['nodes'] == stats['leaves']+stats['branches']
    return {'mask':list(mask), 'indices':h, 'variables':len(keys),
            'clauses':len(clauses), **stats}

def core_debit_controls():
    """Tiny literal set-family checks of frozen nonrich-core hitting covers.
    No graph instance, independent set, or optimization output is involved.
    """
    from itertools import combinations
    vertices = tuple(product(range(3),(0,1)))
    members = tuple(frozenset((i,b[i]) for i in range(3))
                    for b in product((0,1), repeat=3))
    totals = dict(families=0, deletions=0, final_triples=0,
                  frozen_cover_checks=0, retained_core_checks=0)
    for bits in range(1<<len(members)):
        A = {T for i,T in enumerate(members) if bits>>i&1}
        initial = len(A)
        H = {}
        def petals(C):
            return [T-C for T in sorted(A,key=lambda T:tuple(sorted(T))) if C<=T]
        def rich(C):
            p = petals(C)
            return any(not (a&b) for a,b in combinations(p,2))
        def cover(C):
            p = petals(C)
            assert not rich(C)
            if C not in H:
                H[C] = p[0] if p else frozenset()
            assert len(H[C]) <= 3-len(C)
            for x in p:
                assert x&H[C]
                totals['frozen_cover_checks'] += 1
            return H[C]
        removed = set()
        while True:
            bad = next((T for T in sorted(A,key=lambda T:tuple(sorted(T)))
                        if not any(rich(frozenset(C))
                                   for d in range(3) for C in combinations(sorted(T),d))),None)
            if bad is None:
                break
            C = frozenset()
            for step in range(3):
                choices = (bad-C)&cover(C)
                assert choices
                C = C|{min(choices)}
            assert C == bad and C not in removed
            removed.add(C)
            A.remove(bad)
            totals['deletions'] += 1
        assert initial == len(A)+len(removed)
        assert len(removed) <= 6 # (s-1)=1 and one projection/triple
        for T in A:
            assert any(rich(frozenset(C))
                       for d in range(3) for C in combinations(sorted(T),d))
            totals['retained_core_checks'] += 1
        totals['families'] += 1
        totals['final_triples'] += len(A)
    return totals

def main():
    cert = json.loads((ROOT/'certificate.json').read_text())
    assert len(cert) == 18
    assert [tuple(x['mask']) for x in cert] == masks()
    rows = [verify_case(x) for x in cert]
    sumfields = ['variables','clauses','nodes','leaves','branches',
                 'pair_positions','allowed_pair_positions','forbidden_pair_positions',
                 'domination_rows','capacity_rows','triangle_candidates','triangle_rows',
                 'forced_assignments','clause_visits','literal_visits']
    report = {'status':'ALL_18_FINITE_REFUTATIONS_VERIFIED',
              'cases':rows,'totals':{f:sum(r[f] for r in rows) for f in sumfields},
              'pruning_controls':core_debit_controls()}
    print(json.dumps(report,indent=2,sort_keys=True))

if __name__ == '__main__':
    main()
