"""Independent integer audit of finite orientation-specific characteristic spectra."""
from pathlib import Path
from itertools import product,combinations
from math import gcd,prod
import json
P=Path(__file__).parent

def expected(pattern):
 J=json.loads((P.parent/'primecontexts'/'atlas.json').read_text());S={z['prime']:z for z in J};target=[1,1,1];leaf=[1,1,1];L=1;pieces=[]
 for q,where in pattern.items():
  if not where:continue
  if len(where)==1:
   A=where[0];T,E=(i for i in range(3)if i!=A);J0=S[q];m,n=J0["hadamard_order"],J0["context_count"]
   target[T]*=m;target[A]*=n;target[E]*=q;leaf[A]*=q;L*=m*n
   pieces.append(dict(prime=q,target_divisible_axes=[T+1,E+1],leaf_divisible_axis=A+1))
  else:
   T=where[0];J0=S[q]
   for A in where[1:]:
    a,b=J0["hadamard_order"],J0["context_count"];target[T]*=a;target[A]*=b;leaf[A]*=q;L*=a*b//q;pieces.append(dict(prime=q,target_divisible_axis=T+1,leaf_divisible_axis=A+1))
 assert prod(target)==L*prod(leaf)
 bad={}
 for q in pattern:
  old=[]
  for k in range(3):
   others=[i for i in range(3)if i!=k]
   if (leaf[k]%q==0 and target[k]%q!=0)or(prod(leaf[i]for i in others)%q==0 and prod(target[i]for i in others)%q!=0):old.append(k)
  assert old==list(pattern[q]),(q,pattern,old)
  bad[q]=[k+1 for k in old]
 return dict(target=target,primitive=leaf,volume_tight_calls=L,bad_contracted_axes_by_char=bad,tensor_factors=pieces)
if __name__=='__main__':
 PATS=[z for d in range(4)for z in combinations(range(3),d)];cnt=0
 for d,e,f in product(PATS,repeat=3):expected({3:d,5:e,7:f});cnt+=1
 # Use a cyclic placement, so all three primitive axes fail to divide their target sides.
 # Unlike `expected`'s canonical ascending pair order, direct the last pair 3->1.
 B=[(3,0,1,12,256),(5,1,2,20,65536),(7,2,0,28,16777216)];t=[1]*3;l=[1]*3;r=1
 for q,S,T,m,n in B:t[T]*=m;t[S]*=n;l[S]*=q;r*=m*n//q
 assert t==[7168,786432,335544320] and l==[3,5,7] and r==2**54 and all(t[i]%l[i]!=0 for i in range(3));assert prod(t)==r*prod(l)
 bad={}
 for q,S,T,m,n in B:
  bad[q]=[]
  for i in range(3):
   d=prod(t[j]for j in range(3)if j!=i);b=prod(l[j]for j in range(3)if j!=i)
   if (l[i]%q==0 and t[i]%q!=0)or(b%q==0 and d%q!=0):bad[q].append(i+1)
  assert bad[q]==sorted([S+1,T+1])
 print(json.dumps(dict(supported_profile_patterns_checked=cnt,all_three_nondivisible=dict(target=t,primitive=l,volume_tight_calls=r,border_in_all_fields_and_orientations=True,exact_bad=bad,exact_allowed={q:sorted(set([1,2,3])-set(w)) for q,w in bad.items()})),indent=2))
