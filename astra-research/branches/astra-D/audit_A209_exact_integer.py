from collections import Counter
import hashlib,json
from pathlib import Path
import verify_tensor as V
base=Path('../astra-A')
new=base/'FMM-A209-local-native-D13-Hensel-EXACT.json'
native=Path('../../../.local/ref/FastMatrixMultiplication/schemes/known/MerlijnW70_fmm_schemes/7x7x9_m314_ZT.json')
N=json.loads(new.read_bytes());T=json.loads(native.read_bytes())
H=json.loads((base/'FMM-A209-local-native-D13-Hensel.json').read_bytes())
B=json.loads((base/'FMM-A208-local-native-D13-trade-mod4-BINARY.json').read_bytes())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(new)=='b7067ab03bfc6943194b54e8a3a849035bea5f551d464f99e17a2370b558ea94'
assert sha(native)=='068b58e4d92697167eaa05a81cd19a23053a4a9582f8ea7ccaf6de878ae16996'
assert N['n']==T['n']==[7,7,9] and N['m']==313 and T['m']==314
keep=H['unchanged_native_slots'];remove=H['anchors']
assert len(keep)==275 and len(remove)==39 and sorted(keep+remove)==list(range(314))
hist=Counter()
for k,d in zip('uvw',[49,63,63]):
 assert all(len(v)==d and any(v) and all(type(t) is int for t in v) for v in N[k])
 assert N[k][:275]==[T[k][i] for i in keep]
 assert [[t%2 for t in v] for v in N[k][275:]]==B[k][275:]
 hist.update(t for v in N[k] for t in v)
assert set(hist)=={0,1,-1,2,-2,3,-3}
def independent_delta(plus,minus):
 C=Counter()
 def acc(arr,slots,sgn):
  for r in slots:
   a,b,c=[[(i,t) for i,t in enumerate(arr[k][r]) if t] for k in 'uvw']
   for i,x in a:
    for j,y in b:
     for l,z in c:
      C[i,j,l]+=sgn*x*y*z
 acc(plus,range(275,313),1);acc(minus,remove,-1)
 return len(C),sum(v!=0 for v in C.values())
assert independent_delta(N,T)[1]==0
dims,terms,_,layout,_=V.read(new)
out=V.check(dims,terms,'Z')
assert out['active_products']==313 and out['violations']==0
out.update(sha256=sha(new),native_sha256=sha(native),verbatim_native_products=len(keep),deleted_native_products=len(remove),inserted_new_products=N['m']-len(keep),every_replacement_has_identical_mod2_to_binary_seed=True,coefficient_histogram=dict(sorted(hist.items())),exchange_signed_delta_keys=independent_delta(N,T)[0],exchange_signed_delta_violations=0,layout=layout)
print(json.dumps(out,indent=2))
