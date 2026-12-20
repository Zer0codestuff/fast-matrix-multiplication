#!/usr/bin/env python3
"""Independent exact hitting-set bound for polynomial proof supports."""
import json
from pathlib import Path
from functools import lru_cache
from itertools import combinations
def bits(x):
 while x:
  t=x&-x;yield t.bit_length()-1;x^=t
P=Path('strassen_nested_five_parameter_nonlinear_support_packing_m0.json')
J=json.load(P.open());C=J['certificates'];S={k['support'] for k in C};assert 0 not in S
# Remove only supersets of another exact certificate support.
E=[]
for z in sorted(S,key=lambda x:(x.bit_count(),x)):
 if not any(z&a==a for a in E):E.append(z)
def lower(R):
 L=0;z=0
 for h in R:
  if not h&z:L+=1;z|=h
 return L
@lru_cache(None)
def hit(R,k):
 if not R:return 0
 if k==0 or lower(R)>k:return -1
 x=R[0]
 opts=sorted(bits(x),key=lambda j:-sum(r>>j&1 for r in R))
 for j in opts:
  h=hit(tuple(z for z in R if not z>>j&1),k-1)
  if h>=0:return h|(1<<j)
 return -1
for d in range(49):
 v=hit(tuple(E),d)
 if v>=0:
  assert all(v&z for z in E)
  print('certificates',len(C),'distinct supports',len(S),'inclusion-minimal supports',len(E),'minimum hitting size',d,'example',list(bits(v)),'exact cache',hit.cache_info())
  Path('strassen_nested_five_parameter_support_cover_audit_m0.json').write_text(json.dumps({'exact_hitting_lower_bound':d,'hit_set':list(bits(v)),'support_certificates':len(C),'minimal_support_masks':E})+'\n')
  break
