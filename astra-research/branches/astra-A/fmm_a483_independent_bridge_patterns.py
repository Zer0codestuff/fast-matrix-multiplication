"""Complete census of ordered 4-circuits and three binary bridging incidence masks."""
from itertools import permutations,product
import json,collections
from pathlib import Path
from sys import argv
P=[x for x in range(1,16)if x.bit_count()>=2];C=[]
for l0,l1,l2 in permutations(range(1,8),3):
 if l0^l1^l2==0:continue
 l3=l0^l1^l2
 C.append((l0,l1,l2,l3));
assert len(C)==168 and len(set(C))==168
A={};Z=[];dist=collections.Counter();mindeg=None
for m in product(P,repeat=3):
 q=tuple(sum(((r>>i)&1)<<j for j,r in enumerate(m))for i in range(4));H=[L for L in C if all(not e&~f for e,f in zip(L,q))];
 if not H:continue
 # Independent matching interpretation: required 3×4 incidence circuit must use only extant cross contacts.
 for b in H:
  assert all(all(m[j]>>i&1 for j in range(3)if b[i]>>j&1)for i in range(4));assert (b[0]^b[1]^b[2]^b[3])==0
 deg=sum(x.bit_count()for x in m);dist[deg]+=1;Z.append(dict(masks=m,circuits=H));
 if mindeg is None or deg<mindeg:mindeg=deg
for m in product(P,repeat=3):
 # Agrees with ability to select zero-XOR nonzero row labels inside each block's masks, any three independent.
 K=[[b for b in range(1,8)if all(not(b>>j&1)or m[j]>>i&1 for j in range(3))]for i in range(4)];A[m]=sum(1 for b in product(*K)if len(set(b))==4 and not b[0]^b[1]^b[2]^b[3]);
assert {tuple(x['masks']):len(x['circuits'])for x in Z}=={m:k for m,k in A.items()if k}
D=dict(total_masks=len(P)**3,allowed_masks=len(Z),circuits=len(C),total_circuit_assignments=sum(len(x['circuits'])for x in Z),min_diagonal_incidence=mindeg,incidence_histogram=sorted(dist.items()),examples_at_min=[x for x in Z if sum(m.bit_count()for m in x['masks'])==mindeg],scope='Necessary only for exactly three independent bridges in a four-core rank saving. Ordered private-support intersections use nonempty subsets of size ≥2. Output lines are the 4-circuit in a three dimensional binary coefficient space. Direct relation and independent restricted-label enumeration agree.')
print({k:v for k,v in D.items()if k!='examples_at_min'})
with Path(argv[1]).open('x')as f:json.dump(D,f,indent=2);f.write('\n')
