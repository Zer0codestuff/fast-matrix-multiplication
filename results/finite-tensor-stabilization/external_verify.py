from itertools import product,combinations
import json
# Literal grouped label bijection controls for rainbow hypergraphs.
n=0
for r in (2,3,4):
 for es in product(range(1,4),repeat=3):
  P=es[0]*es[1]*es[2]
  # distinct new tuples identify one physical GHZ label, copied on r colors
  seen=set()
  for a in range(es[0]):
   for b in range(es[1]):
    for c in range(es[2]):
     x=(a*es[1]+b)*es[2]+c
     t=(x,)*r
     assert t not in seen;seen.add(t)
  assert len(seen)==P and seen=={(i,)*r for i in range(P)}
  n+=len(seen)
print(json.dumps(dict(rainbow_grouped_label_tuples=n),indent=2,sort_keys=True))
