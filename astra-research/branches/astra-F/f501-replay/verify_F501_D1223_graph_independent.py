"""Recompute the common graph from its three pinned local guard certificates."""
from pathlib import Path
from hashlib import sha256
from collections import Counter,deque
from itertools import product
import json
p=Path(__file__).parent
D=p.parent.parent/'astra-D'
S=D/'verify-D1223-DPS48-common-unit-anchor-graph.json'
raw=S.read_bytes()
assert sha256(raw).hexdigest()=='e4b28818c60f282c2fb37907c0ff6a9ec7e66c073127ec06727fdaa8500389b1'
U=json.loads(raw)
X={}
for name,pin in U['inputs'].items():
 q=(D/name).read_bytes();assert sha256(q).hexdigest()==pin
 X[name.split('-')[1].lstrip('D')]=json.loads(q)
V=[]
for a in range(3):
 out=[]
 for label in ('1206','1204','1202'):
  d=next((v for v in X[label]if v['a']==a),None)
  if d is not None:
   out.append([tuple(x)for x in d['edges' if label=='1206' else 'stable_edges']])
 assert all(len(q)==len(set(q))==512 for q in out)
 common=set.intersection(*map(set,out));assert len(common)==512
 assert sorted(common)==list(map(tuple,U['vertices'][a]['edges']))
 adj=[{j for i,j in common if i==k}for k in range(32)]
 distances=[]
 for root in range(32):
  tree={root:0};front=deque([root])
  while front:
   i=front.popleft()
   for j in adj[i]:
    if j not in tree:tree[j]=tree[i]+1;front.append(j)
  assert len(tree)==32
  distances.append(max(tree.values()))
 V.append(dict(a=a,arrays=len(out),intersection_edges=len(common),out_degree_hist=Counter(map(len,adj)),all_root_directed_diameter=max(distances)))
P=D/'verify-D1220-DPS48-noncentral-normalizer-determinants.json'
X=P.read_bytes();assert sha256(X).hexdigest()=='1f73b60b2e8469378d318d5a8a62d63a46bdf0af21112ca34d143e8e0d9dad98'
J=json.loads(X);assert len(J)==4 and all(z['edge_min_order']==0 for z in J)
out=p/'verify_F501_D1223_graph_independent.json'
out.write_text(json.dumps(dict(vertices=V,all_four_unnormalized_min_orders_zero=True),indent=2)+'\n')
print(sha256(out.read_bytes()).hexdigest(),V)
