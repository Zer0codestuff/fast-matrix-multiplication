"""Fixed finite exact controls for the two static cardinality theorems."""
from collections import Counter
from itertools import combinations
from math import isqrt
import json

counts = Counter()
max_tau = {}
max_deficit = {}


def require(condition, label):
    assert condition, label
    counts[label] += 1


def literal_neighborhoods(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def mis_controls(adj, maximal, *, full_check):
    n = len(adj)
    k = len(maximal)
    V = (1 << n) - 1
    alpha = max(map(int.bit_count, maximal))
    tau = n - alpha
    require(len(maximal) == len(set(maximal)), 'listed_mis_distinct')
    require(len(adj) == len(set(adj)), 'literal_open_twin_free')
    pattern = [0] * n
    for j, I in enumerate(maximal):
        dominated = I
        for v in vertices(I):
            require(not (adj[v] & I), 'literal_listed_independence')
            dominated |= adj[v]
            pattern[v] |= 1 << j
        require(dominated == V, 'literal_listed_maximality')
    require(all(pattern) and len(set(pattern)) == n, 'distinct_nonempty_membership')
    for u, v in combinations(range(n), 2):
        require(bool(adj[u] & (1 << v)) == (not bool(pattern[u] & pattern[v])),
                'physical_adjacency_membership_equivalence')
    if n:
        require(k * alpha + k >= 2 * n, 'fixed_n_two_membership_bound')
        require(4 * k * alpha + 8 * k + k * k >= 12 * n,
                'fixed_n_three_membership_bound')
        require((alpha + k + 2) ** 2 >= 9 * n, 'fixed_n_deficit_upper_integer')
    if k >= 2:
        require(tau <= (k - 1) * (1 << ((k - 2) // 2)), 'exponential_upper')
    else:
        require(tau == 0, 'one_mis_zero_tau')

    if full_check:
        sizes = Counter(p.bit_count() for p in pattern)
        coord_pairs = [p for p in pattern if p.bit_count() == 2]
        require(sizes[1] <= k, 'single_coordinate_census')
        require(4 * len(coord_pairs) <= k * k, 'two_coordinate_triangle_free_bound')
        for p, q, r in combinations(coord_pairs, 3):
            require(not(p & q and p & r and q & r) or bool(p & q & r),
                    'literal_two_pattern_helly')
        require(sum(p.bit_count() for p in pattern) == sum(map(int.bit_count, maximal)),
                'literal_double_count_memberships')
        for i, A in enumerate(maximal):
            if A.bit_count() != alpha:
                continue
            other = [j for j in range(k) if j != i]
            trace = {j: A & maximal[j] for j in other}
            cover = 0
            for x in other:
                mask = sum(1 << j for j in other if trace[j] & ~trace[x] == 0)
                d = mask.bit_count()
                require(1 <= d <= k - 1 and mask & (1 << x), 'trace_downset_valid')
                B = sum(1 << v for v in vertices(V & ~A)
                        if pattern[v] & (1 << x) and pattern[v] & ~mask == 0)
                cover |= B
                require(B.bit_count() <= 1 << (d - 1), 'first_group_bound')
                require(B & ~maximal[x] == 0, 'actual_group_subset_star')
                require((maximal[x] & ~A).bit_count() <= (A & ~maximal[x]).bit_count(),
                        'largest_star_exchange_cardinality')
                require((A & ~maximal[x]).bit_count() <= 1 << (k - 1 - d),
                        'opposite_group_bound')
                for u in vertices(A & ~maximal[x]):
                    require(pattern[u] & mask == 0 and pattern[u] & (1 << i),
                            'opposite_pattern_exclusion')
                for v in vertices(B):
                    require(trace[x] == A & ~adj[v], 'group_actual_non-neighbor_trace')
            require(cover == (V & ~A), 'union_covers_entire_outside')
    return k, alpha, tau


# Exhaustive fixed-size controls: these ranges are deliberately hard-coded.
for n in range(1, 7):
    pairs = list(combinations(range(n), 2))
    V = (1 << n) - 1
    for mask in range(1 << len(pairs)):
        counts['tiny_graphs_total'] += 1
        adj = literal_neighborhoods(n, [e for j, e in enumerate(pairs) if mask & (1 << j)])
        if len(set(adj)) != n:
            continue
        counts['tiny_twin_free_graphs'] += 1
        admissible = []
        for I in range(1 << n):
            counts['tiny_literal_subset_visits'] += 1
            if any(adj[v] & I for v in vertices(I)):
                continue
            dominated = I
            for v in vertices(I):
                dominated |= adj[v]
            if dominated == V:
                admissible.append(I)
        k, alpha, tau = mis_controls(adj, admissible, full_check=True)
        max_tau[str(k)] = max(max_tau.get(str(k), -1), tau)
        max_deficit[str(n)] = max(max_deficit.get(str(n), -n - 2), tau - k)


def split_literal(m, l):
    sizes = [m + (1 << m), l + (1 << l)]
    offsets = [0, sizes[0]]
    n = sum(sizes)
    edges = []
    maximal = []
    for c, offset in zip((m, l), offsets):
        edges.extend((offset + u, offset + v) for u, v in combinations(range(c), 2))
        for s in range(1 << c):
            for i in range(c):
                if s & (1 << i):
                    edges.append((offset + i, offset + c + s))
        maximal.append(((1 << (1 << c)) - 1) << (offset + c))
        for i in range(c):
            maximal.append((1 << (offset + i)) | sum(1 << (offset + c + s)
                            for s in range(1 << c) if not (s & (1 << i))))
    edges.extend((u, v) for u in range(sizes[0]) for v in range(sizes[0], n))
    adj = literal_neighborhoods(n, edges)
    # Literal structural covering of every independent-pair type and maximality.
    for side, c, offset in zip(range(2), (m, l), offsets):
        for u, v in combinations(range(offset, offset + sizes[side]), 2):
            if adj[u] & (1 << v):
                continue
            require(any((I & (1 << u)) and (I & (1 << v)) for I in maximal),
                    'split_independent_pair_extends')
        for v in range(offset, offset + sizes[side]):
            require(all(adj[v] & (1 << w) for w in range(offsets[1-side], offsets[1-side] + sizes[1-side])),
                    'split_all_cross_edges')
    k, alpha, tau = mis_controls(adj, maximal, full_check=False)
    require(k == m + l + 2 and alpha == 1 << max(m, l), 'split_exact_parameters')
    require(tau == (1 << min(m, l)) + m + l, 'split_exact_tau')
    return {'m': m, 'l': l, 'n': n, 'k': k, 'alpha': alpha, 'tau': tau}

split_examples = [split_literal((k - 2) // 2, k - 2 - (k - 2) // 2) for k in range(2, 19)]


# Every order from 9 through 220: literal coordinate pairs and physical stars.
order_examples = []
for n in range(9, 221):
    p = isqrt(n)
    q = (n + p - 1) // p
    omitted = p * q - n
    pairs = [(i, p + j) for i in range(p) for j in range(q) if not (i == j < omitted)]
    require(len(pairs) == n and len(set(pairs)) == n, 'fixed_order_exact_pair_count')
    require(0 <= omitted < p <= q <= p + 2, 'fixed_order_rounding_bounds')
    stars = [sum(1 << v for v, e in enumerate(pairs) if x in e) for x in range(p + q)]
    require(min(map(int.bit_count, stars)) >= 2, 'physical_endpoint_degree_at_least_two')
    sets = [set(e) for e in pairs]
    edges = [(u, v) for u, v in combinations(range(n), 2) if not (sets[u] & sets[v])]
    adj = literal_neighborhoods(n, edges)
    for u, v in combinations(range(n), 2):
        common = sets[u] & sets[v]
        if not common:
            continue
        require(len(common) == 1, 'distinct_pairs_have_unique_common_endpoint')
        z = next(iter(common))
        # Every pair meeting the first two is in their unique star.
        for w in range(n):
            if not (adj[u] & (1 << w)) and not (adj[v] & (1 << w)):
                require(z in sets[w], 'physical_pairwise_intersection_star_forcing')
    k, alpha, tau = mis_controls(adj, stars, full_check=False)
    require(k == p + q and alpha <= q, 'fixed_order_exact_star_parameters')
    require(alpha + k <= 3 * p + 4, 'fixed_order_lower_integer')
    if n in (9, 10, 15, 16, 17, 63, 64, 65, 99, 100, 101, 209, 210, 220):
        order_examples.append({'n': n, 'p': p, 'q': q, 'k': k, 'alpha': alpha, 'tau': tau})

print(json.dumps({'counts': dict(sorted(counts.items())),
                  'total_counted_controls_and_visits': sum(counts.values()),
                  'tiny_max_tau_by_k': max_tau,
                  'tiny_max_tau_minus_k_by_n': max_deficit,
                  'split_examples': split_examples,
                  'selected_fixed_order_examples': order_examples}, sort_keys=True, indent=2))
