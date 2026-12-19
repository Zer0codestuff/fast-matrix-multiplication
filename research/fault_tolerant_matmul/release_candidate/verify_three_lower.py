"""Small exact lower witness for separate three-plus-two probes and physical repeats."""
from verify import D, W,states,sign_normal
import itertools,collections,json
j=[15,19,70,71];a=[states[i] for i in j]
def dt(u,v,w):
    return sum(u[i]*(v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3]) for i in range(3))
rel=(-1,1,1,-1)
assert all(sum(c*x for c,x in zip(rel,v))==0 for v in zip(*a))
axes=(14,37,40)
ds=[dt(*(tuple(a[k][z] for z in axes) for k in u)) for u in itertools.combinations(range(4),3)]
assert all(abs(d)==1 for d in ds)
groups=[[k for k,w in enumerate(W) if sign_normal(w)==v] for v in a]
cost=sorted(map(len,groups));assert cost==[2,2,2,3]
assert all(len(set(g)&set(h))==0 for g,h in itertools.combinations(groups,2))
print(json.dumps(dict(output_directions=j,genuine_rank=3,maximal_minor_axes=axes,three_column_minors=ds,relation=rel,physical_product_groups=groups,required_rechecks=cost[0]+cost[1],separate_architecture_worst_products=313+5*7+cost[0]+cost[1]),indent=2))
