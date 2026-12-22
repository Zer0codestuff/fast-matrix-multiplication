"""Exact finite checks of signed tape packets + cubic isolator combinatorics."""
import itertools as it
import json
import random

P = 101


def lagrange(x, roots, i):
    y = 1
    for j, a in enumerate(roots):
        if j != i:
            y = y * (x-a) * pow(roots[i]-a, -1, P) % P
    return y


def tens(a, b, c):
    return [x*y*z % P for x in a for y in b for z in c]


def program(n, groups, alter=None, waste=False):
    basis = [[int(i == j) for j in range(n)] for i in range(n)]
    native = [tens(x, x, x) for x in basis]
    terms, expected = list(native), []
    for group_index, group in enumerate(groups):
        g = len(group)
        roots = [s+1 for s in group]
        nodes = list(range(30, 30+2*g-1))
        own = []
        for j, v in enumerate(nodes):
            a, c = [0]*n, [0]*n
            for i, t in enumerate(group):
                a[t] = lagrange(v, roots, i)
                c[t] = -lagrange(roots[i], nodes, j) % P
                assert a[t] and c[t]
            own.append(len(terms))
            terms.append(tens(a, a, c))
        if alter == group_index:
            s = group[0]
            term = tens(basis[s], basis[s], basis[s])
            own += [len(terms), len(terms)+1]
            terms += [term, [(-a) % P for a in term]]
        expected.append(frozenset(group + own))
    if waste:
        a, b = [group[0] for group in groups[:2]]
        term = tens(basis[a], basis[b], basis[a])
        expected.append(frozenset([len(terms), len(terms)+1]))
        terms += [term, [(-a) % P for a in term]]
    assert all(sum(x) % P == 0 for x in zip(*terms))
    return terms, set(expected)


def components(columns):
    pivots, parent = {}, list(range(len(columns)))

    def find(k):
        while parent[k] != k:
            k = parent[k]
        return k

    for j, c in enumerate(columns):
        v, rel = list(c), [0]*len(columns)
        rel[j] = 1
        for i in sorted(pivots):
            if (e := v[i]):
                v0, r0 = pivots[i]
                v = [(x-e*y) % P for x, y in zip(v, v0)]
                rel = [(x-e*y) % P for x, y in zip(rel, r0)]
        p = next((i for i, x in enumerate(v) if x), None)
        if p is None:
            for i, a in enumerate(rel):
                if a:
                    parent[find(i)] = find(j)
        else:
            assert p not in pivots
            mul = pow(v[p], -1, P)
            pivots[p] = ([x*mul % P for x in v], [x*mul % P for x in rel])
    return {frozenset(j for j in range(len(columns)) if find(j) == i)
            for i in {find(j) for j in range(len(columns))}}


def greedy(packet):
    n = len(packet)
    full_packet = [tuple((a+j) % 3 for a in (0, *u))
                   for u in packet for j in range(3)]
    survivors = [u for u in full_packet if u[0] == 0]
    assert len(full_packet) == 3*n and len(survivors) == n
    factors, bc, tc = [(0,1), (0,2)], 0, 0
    while len(survivors) > 1:
        axis = next(k for k in range(1,len(survivors[0]))
                    if len({s[k] for s in survivors}) > 1)
        vals = sorted({s[axis] for s in survivors})
        bins = [[s for s in survivors if s[axis] == v] for v in vals]
        u = min(range(len(bins)), key=lambda j: len(bins[j]))
        factors.extend((axis,v) for j,v in enumerate(vals) if j != u)
        survivors = bins[u]
        bc += len(bins) == 2
        tc += len(bins) == 3
    assert 2**bc*3**tc <= n
    assert (2**(bc+2*tc) <= n**2 or n == 1) # weaker sanity bound
    assert 3**(bc+2*tc) <= n*n
    survivors2 = [u for u in full_packet if all(u[k] != v for k,v in factors)]
    assert survivors == survivors2
    assert len(factors) == 2+bc+2*tc
    return bc, tc


def main():
    exact_examples = []
    for groups, alter, waste in [
        ([[0],[1,2],[3,4,5,6]], None, False),
        ([[0],[1,2],[3,4,5,6]], 1, True),
        ([[0,1,2],[3,4,5]], 0, False),
        ([[0,1,2],[3,4,5]], None, True),
        ([[0],[1],[2],[3]], None, False),
        ([[0,1,2,3,4,5]], None, False),
    ]:
        n = sum(map(len,groups))
        many, expected = program(n, groups, alter, waste)
        got = components(many)
        assert got == expected, (got, expected)
        eff = 0
        for block in got:
            S = block.intersection(range(n))
            g, m = len(S), len(block-S)
            assert m >= 2*g-1
            if g and m == 2*g-1:
                eff += 1
                for j in block-S:
                    assert all(not x or set(abc) <= S for abc,x in zip(
                               it.product(range(n),repeat=3), many[j]))
            assert all(sum(many[j][i] for j in block) % P == 0
                       for i in range(n**3))
        assert eff >= 2*n-(len(many)-n)
        exact_examples.append({'n':n,'tape_length':len(many)-n,'efficient':eff})

    rng=random.Random(279)
    packets=0
    shape_counts = set()
    for h in range(1,8):
        s=list(it.product(range(3),repeat=h-1))
        if h<=3:
            sets=[list(it.compress(s,[(mask>>i)&1 for i in range(len(s))]))
                  for mask in range(1, 1<<len(s))]
        else:
            sets=[rng.sample(s,rng.randrange(1,len(s)+1)) for _ in range(133)]
            sets.extend([[x for x in s if all(y < b for y in x)] for b in [2,3]])
        for packet in sets:
            shape_counts.add(greedy(packet))
            packets+=1
    print(json.dumps({'exact_examples':exact_examples,'packet_sets':packets,
                      'distinct_greedy_shapes':len(shape_counts),
                      'status':'PASS'},indent=2))


if __name__ == '__main__':
    main()
