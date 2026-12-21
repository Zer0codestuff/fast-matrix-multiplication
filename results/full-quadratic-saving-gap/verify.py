#!/usr/bin/env python3
"""Exact finite checks for approximate readbacks, observer blocks and plus births."""
import itertools as it
import json
import random
from collections import defaultdict
from fractions import Fraction


def rank(rows, p):
    piv = {}
    for w in rows:
        w = [a % p for a in w]
        for j, x in enumerate(w):
            if not x:
                continue
            if j not in piv:
                a = pow(x, -1, p)
                piv[j] = [a * v % p for v in w]
                break
            w = [(a-x*b) % p for a,b in zip(w,piv[j])]
    return len(piv)


def null_covectors(mat, p):
    return [f for f in it.product(range(p), repeat=len(mat)) if any(f)
            and all(sum(a*b for a,b in zip(f,c)) % p == 0 for c in zip(*mat))]


def block_check(p):
    base = [v for v in it.product(range(p), repeat=3) if any(v)]
    walks = list(it.product(range(len(base)), repeat=3))
    groups = walks + walks[:len(walks)//3]
    ratio = Fraction(0)
    for f in base:
        zeros = [sum(a*b for a,b in zip(f,h)) % p == 0 for h in base]
        bad = sum(all(zeros[i] for i in walk) for walk in groups)
        pure = Fraction(sum(zeros),len(base))**3
        assert bad <= 2*pure*len(groups)
        ratio = max(ratio,Fraction(bad,len(groups)))
    return {'field':p,'walks':len(walks),'partial_cycle_edges':len(groups),
            'dual_vectors':len(base),'worst_zero_fraction':str(ratio)}


def fixture(p):
    ed = list(it.combinations(range(4),2))
    inc = [[e for e,ends in enumerate(ed) if v in ends] for v in range(4)]
    L = 2
    es = list(it.product(range(6),range(L)))
    ec = {x:i for i,x in enumerate(es)}
    tuples = [(v,t) for v in range(4)
              for t in it.product(range(L),repeat=len(inc[v]))]
    support = [set(zip(inc[v],t)) for v,t in tuples]
    # X/Y use two distinct incidence positions per replica. Test columns belong
    # to the corresponding vertex; the edge and observer rows are fully fixed.
    keys = [(e,j,v) for e,j in es for v in ed[e]]
    fix_y = defaultdict(set)
    for h,(v,t) in enumerate(tuples):
        for e,j in zip(inc[v],t):
            fix_y[e,j,v].add(len(es)+h)
    U = len(es)+len(tuples)
    rng = random.Random(9731+p)
    cases = 0; choices = 0; adjacent = 0; nulls = 0; legs = 0
    previous = None
    target = (1,0,0,1,0,1)
    assert all(any(target[e] if ed[e][1]==v else 1-target[e]
                   for e in inc[v]) for v in range(4))
    all_rows = []
    for idx in range(144):
        data = {}
        for e,j in es:
            i,k = ed[e]
            kind = idx % 6
            if kind == 0: u = target[e]
            elif kind == 1: u = 1-target[e] if (e+j)%3==0 else target[e]
            elif kind == 2: u = 1-target[e] if j==0 else target[e]
            else: u = rng.randrange(p)
            vv = 1-u if kind<5 or rng.randrange(8) else rng.randrange(p)
            data[e,j,i],data[e,j,k] = u%p,vv%p
        vals = [set() for _ in ed]
        invalid = 0
        for e,j in es:
            i,k=ed[e]
            a,b = data[e,j,i],data[e,j,k]
            if (a+b)%p!=1:
                invalid+=1
            elif a in (0,1):
                vals[e].add(a)
            else:
                vals[e].update((0,1))
        dec = tuple(min(v or {0}) for v in vals)
        if previous:
            unlike=sum(any(data[e,j,i]!=previous[0][e,j,i] for i in ed[e]) for e,j in es)
            assert sum(x!=y for x,y in zip(dec,previous[1]))<=unlike
            difference = [[(data[k]-previous[0][k]) if (k[0],k[1])==ej else 0
                           for ej in es] for k in keys]
            assert rank(difference,p)==unlike
            adjacent+=1
        previous=(data,dec)
        # Edge sum discrepancies, witness rows and observer rows.
        edge_rows = [[(1-sum(data[e,j,i] for i in ed[e])) if (e,j)==other else 0
                      for other in es]+[0]*len(tuples) for e,j in es]
        obs = [[(target[e]-data[e,j,ed[e][0]]) if j==k else 0 for e,j in es]
               for k in range(L)]
        test_rows = []
        for h,(v,t) in enumerate(tuples):
            loc = [(e,j,v) for e,j in zip(inc[v],t)]
            w = [0]*len(loc)
            avail = [k for k,row in enumerate(loc) if data[row]==0]
            if avail:
                w[avail[0]]=1
            if idx%7==0:
                w = [rng.randrange(p) for _ in loc]
            row = [0]*U
            for c,x in zip(loc,w):
                row[ec[c[:2]]] -= x*data[c]
                for test in fix_y[c]:
                    row[test] -= x
            row[len(es)+h] += 1
            # All other overlapping vertex-test cells are free mask positions.
            for q,(oth,_) in enumerate(tuples):
                if q!=h and oth==v and support[h]&support[q]:
                    row[len(es)+q] = 0
            test_rows.append(row)
        defect = rank(edge_rows+test_rows+[v+[0]*len(tuples) for v in obs],p)
        assert invalid<=defect
        for f in null_covectors(obs,p):
            options = list(dec)
            for e,j in es:
                if f[j]==0:
                    continue
                assert data[e,j,ed[e][0]]==target[e]
                if sum(data[e,j,i] for i in ed[e])%p==1:
                    options[e]=target[e]
            assert sum(x!=y for x,y in zip(options,target))<=invalid
            assert all(a in (v or {0,1}) for a,v in zip(options,vals))
            nulls+=1
        for orient in it.product(*(sorted(v or {0,1}) for v in vals)):
            bad = [v for v in range(4) if all((orient[e] if ed[e][0]==v else 1-orient[e])
                                             for e in inc[v])]
            assert len(bad)<=6*defect
            for v in bad:
                reps = []
                for e in inc[v]:
                    eligible = [j for j in range(L) if sum(data[e,j,i] for i in ed[e])%p==1
                                and (data[e,j,ed[e][0]] not in (0,1) or
                                     data[e,j,ed[e][0]]==orient[e])]
                    if not eligible:
                        break
                    reps.append(eligible[0])
                else:
                    h=tuples.index((v,tuple(reps)))
                    cols = [ec[e,j] for e,j in zip(inc[v],reps)]+[len(es)+h]
                    assert any(test_rows[h][c]%p for c in cols)
                    legs+=1
            choices+=1
        all_rows.append(defect)
        cases+=1
    return {'field':p,'compared_orientations':adjacent,'readback_defects':cases,
            'cube_choices':choices,'one_vertex_violations_certified':legs,
            'observer_left_nulls':nulls,'exact_defect_ranks':sorted(set(all_rows))}


def plus(p):
    a,H,B,d,e,c = ({0:1},{1:1},{0:1,1:1},{2:1},{0:1},{1:1})
    def add(x,y,w=1):
        o=[0]*4
        for i,t in x.items(): o[i]+=t
        for i,t in y.items(): o[i]+=w*t
        return {i:t%p for i,t in enumerate(o) if t%p}
    def values(ts):
        C=defaultdict(int)
        for x,y,z in ts:
            assert x and y and z
            for (i,u),(j,v),(k,w) in it.product(x.items(),y.items(),z.items()):
                C[i,j,k]+=u*v*w
        return [C[k]%p for k in it.product(range(4),repeat=3)]
    for delta in (1,-1):
        old=[(add(a,H),B,e),(a,d,c)]
        mid=[(H,B,e),(a,add(B,d,delta),e),(a,d,add(c,e,-delta))]
        updated=[(add(a,H),add(B,d,delta),e),(a,d,add(c,e,-delta)),
                 (H,{2:-delta%p},e)]
        assert values(old)==values(mid)==values(updated)
    return {'field':p,'ordered_positions_per_identity':64,'signs':2,'states':3}


print(json.dumps({'observer_blocks':[block_check(p) for p in (2,3)],
                  'readbacks':[fixture(p) for p in (2,3,5)],
                  'plus':[plus(p) for p in (2,3,5)]},sort_keys=True,indent=2))
