"""Look for a real rank312 via a dependent helper pair and one rank-one exterior slice."""
import json,itertools,collections
F=json.load(open('FMM-A720-dependency-prerequisite-for-unrestricted-thaw.json'))
G=json.load(open('FMM-A700-all-projected-atoms-raw-audit.json'))
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
def mask(I):return sum(1<<j for j in I)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def lf(x):return [i for i in range(x.bit_length())if x>>i&1]
L=[]
for C in F:
 b=C['block'];a=C['axis'];z='uvw'[a];P=next(q for q in G if [q['block'],q['axis']]==[b,a]);assert P['status']=='unsatisfiable'
 g=collections.defaultdict(list)
 for r in P['profiles']:
  if r['raw_rank']!=1:continue
  for x in itertools.combinations(r['support'],2):g[x].append(r['support'])
 R=[];found=[]
 for h in C['dependent_pairs']:
  U=bt(O[z][h[0]]);V=bt(O[z][h[1]])
  Z=dict(helpers=h,equal_literal_free_factor=U==V,rankone_lifts=g[tuple(h)],native_difference_support=lf(U^V))
  if U==V and Z['rankone_lifts']:found.append(Z)
  R.append(Z)
 print(b,a,'dependent pairs',len(R),'equal original free factor',sum(r['equal_literal_free_factor']for r in R),
       'allow one paid outside product',sum(bool(r['rankone_lifts'])for r in R),
       'direct rank312',len(found),'positive pairs',[r['helpers']for r in R if r['rankone_lifts']],flush=True)
 L.append(dict(block=b,axis=a,profiles=R,direct_312=found))
with open('FMM-A721-dependent-helper-single-outside-product.json','x')as file:json.dump(L,file,separators=(',',':'));file.write('\n')
