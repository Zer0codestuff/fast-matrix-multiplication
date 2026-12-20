#!/usr/bin/env python3
"""The exact minimum number of additive triples among 9 distinct nonzero parity columns in F_2^4."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
H=Counter()
for A in combinations(range(1,16),9):
 B=set(A);t=sum((a^b in B) for a,b in combinations(A,2))
 assert t%3==0
 H[t//3]+=1
assert H=={4:105,6:2800,7:1680,8:420}
print(dict(sorted(H.items())))
Path('strassen_nested_quota3_nine_distinct_parity_columns.json').write_text(json.dumps(H,separators=(',',':'))+'\n')
