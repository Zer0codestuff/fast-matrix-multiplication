from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path
import json

def replay_local():
    total = 0
    for target in range(2):
        for p in range(2):
            for q in range(2):
                count = {(a,b):0 for a in range(8) for b in (-1,0,1)}
                for i in range(16):
                    for j in range(16):
                        s = p + 2*i + q + 2*j
                        h = s//2
                        h += (bool(s&1) and h%2 != target)
                        count[h%8,2*h-s] += 1
                        total += 1
                for a in range(8):
                    for err in (-1,0,1):
                        expected = 32 if (err == 0 if p == q else err != 0 and a%2 == target) else 0
                        assert count[a,err] == expected, (target,p,q,a,err,count[a,err],expected)
    return total

def obj(state, mode):
    x,v = state
    z = x*x
    f = v-z/4
    return (v, f+z/4-z*z/8, f, f+z/11)[mode]

def combine(a,b,epsilon):
    x,v = a
    y,w = b
    u = (1-epsilon*x*y)/2
    return u,(v+w+u)/4

def one(x, V, kmax):
    aligned = x,V
    states = {aligned}
    rows = []
    for h in range(1,kmax+1):
        next_states = set()
        potential_checks = 0
        left_sets = tuple(states)
        for a,b in combinations_with_replacement(left_sets,2):
            c = combine(a,b,1)
            next_states.add(c)
            if h > 1:
                u = combine(a,b,-1)
                next_states.add(u)
                assert all(obj(c,j) <= obj(u,j) for j in range(4))
            aa,bb = combine(a,a,1),combine(b,b,1)
            for j in range(4):
                assert 2*obj(c,j) >= obj(aa,j)+obj(bb,j), (a,b,j)
                potential_checks += 1
        aligned = combine(aligned,aligned,1)
        states = next_states
        assert aligned in states
        for j in range(4):
            assert min(obj(s,j) for s in states) == obj(aligned,j),(h,j)
        rows.append(dict(height=h,distinct_states=len(states),potential_checks=potential_checks,
                         variance_float=float(aligned[1]),
                         variance_minimizers=sum(s[1] == aligned[1] for s in states)))
    return dict(seed_magnitude=str(x),seed_variance=str(V),rows=rows)

def adaptive(x, V, kmax):
    aligned = x,V
    states = {((1-x)/2,V)}
    rows = []
    for h in range(1,kmax+1):
        next_states = set()
        for (q,v),(r,w) in combinations_with_replacement(tuple(states),2):
            a,b = q*(1-r),(1-q)*r
            same = (1-a-b)/2
            for i in (0,1):
                for j in (0,1):
                    next_states.add((same+i*a+j*b,(v+w+a+b)/4))
        aligned = combine(aligned,aligned,1)
        states = next_states
        assert min(v for q,v in states) == aligned[1]
        assert all(min(obj((abs(2*q-1),v),j) for q,v in states) == obj(aligned,j) for j in range(4))
        rows.append(dict(height=h,distinct_states=len(states)))
    return rows

out = dict(adaptive_checks=[adaptive(Q(0),Q(0),4),adaptive(Q(1,16),Q(1,12),4),adaptive(Q(3,5),Q(5,18),4)],
           exact_local_transitions=replay_local(),
           checks=[one(Q(0),Q(0),5),one(Q(1,16),Q(1,12),5),one(Q(3,5),Q(5,18),5)])
Path('PAIRWISE-RNE-EVEN-TIE-VARIANCE-OPTIMALITY-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
