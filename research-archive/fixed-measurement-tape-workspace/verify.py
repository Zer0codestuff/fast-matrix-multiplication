#!/usr/bin/env python3
"""Portable exact checks for fixed tape workspace and one-word output ordering."""
from collections import defaultdict
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from operator import mul
from pathlib import Path
import contextlib
import io
import json
import sys
import verify_expiry as expiry
import verify_measurement as measurement

STRASSEN = (
 ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
 ((0,0,1,1),(1,0,0,0),(0,1,0,-1)),
 ((1,0,0,0),(0,1,0,-1),(0,0,1,1)),
 ((0,0,0,1),(-1,0,1,0),(1,1,0,0)),
 ((1,1,0,0),(0,0,0,1),(-1,0,1,0)),
 ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
 ((0,1,0,-1),(0,0,1,1),(1,0,0,0)),
)

def determinant(a):
    return sum((-1)**sum(pi[i]>pi[j] for i in range(len(pi)) for j in range(i+1,len(pi)))
               *reduce(mul,(a[i][j] for i,j in enumerate(pi)),1)
               for pi in permutations(range(len(a))))

def check_native():
    coefficients=0
    for i,j,h in product(range(4),repeat=3):
        value=sum(a[i]*b[j]*c[h] for a,b,c in STRASSEN)
        assert value==int(i%2==j//2 and h//2==j%2 and h%2==i//2)
        coefficients+=1
    rows=(0,8,3,12,7,9,6)
    minor=[[a[k//4]*b[k%4] for a,b,_ in STRASSEN] for k in rows]
    det=determinant(minor)
    assert abs(det)==1
    return {"base_multiplication_coefficients":coefficients,
            "paired_minor_rows_zero_based":rows,"paired_minor_determinant":det,
            "third_factor_order":"row-major transposed physical output"}

def order_distance(graph,num):
    d=max(3,1+max(sum(i in edge for edge in graph) for i in range(num)))
    coordinates=len(graph)
    graph_rows=[sum(1<<j for j,e in enumerate(graph) if i in e) for i in range(num)]
    private=set()
    for i,row in enumerate(graph_rows):
        private.add(coordinates)
        for _ in range(d-row.bit_count()):
            graph_rows[i]|=1<<coordinates
            coordinates+=1
    universal=coordinates
    for i in range(num):
        graph_rows[i]|=((1<<(d+2))-1)<<universal
    coordinates+=d+2
    fillers=[1<<i for i in range(coordinates) if i not in private]
    rows=graph_rows+fillers
    assert len(rows)==coordinates and expiry.ranks(rows)==coordinates
    costs=[[min(y.bit_count(),(x^y).bit_count()) for y in rows] for x in rows]
    def missing(pi):
        return sum(tuple(sorted((a,b))) not in graph for a,b in zip(pi,pi[1:]))
    predicted=len(fillers)+2*d+1+(num-1)*(2*d-2)+2*min(
        map(missing,permutations(range(num))))
    @lru_cache(None)
    def dp(end,mask):
        bit=1<<end
        if mask==bit: return rows[end].bit_count()
        return min(dp(j,mask^bit)+costs[j][end] for j in range(len(rows))
                   if j!=end and (mask>>j)&1)
    actual=min(dp(last,(1<<len(rows))-1) for last in range(len(rows)))
    assert actual==predicted
    dp.cache_clear()
    return len(rows)

def check_graphs():
    count=0; max_size=0
    for num in (2,3):
        edges=tuple(combinations(range(num),2))
        for mask in range(1<<len(edges)):
            graph=set(e for j,e in enumerate(edges) if (mask>>j)&1)
            max_size=max(max_size,order_distance(graph,num))
            count+=1
    return {"graphs_checked_by_exact_subset_order_dp":count,
            "max_square_matrix_size_in_dp":max_size}

def capture(fn):
    b=io.StringIO()
    with contextlib.redirect_stdout(b):
        fn()
    return json.loads(b.getvalue())

def main():
    report={"dependent_measurement_tape":capture(measurement.main),
            "expiry_profile_dp":capture(expiry.main),
            "standard_native_base":check_native(),
            "binary_square_free_order":check_graphs()}
    result=json.dumps(report,indent=2,sort_keys=True)+"\n"
    if "--check" in sys.argv:
        stored=json.loads(Path(__file__).with_name("replay.json").read_text())
        assert json.loads(result)==stored
    print(result,end="")

if __name__=="__main__":
    main()
