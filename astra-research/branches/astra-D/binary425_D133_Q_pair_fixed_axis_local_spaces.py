"""Linear local fixed-ray charts in exact rank32 pair spans."""
from flint import fmpz_mat
from binary425_D116_alphaevolve_jacobian_orbit import Z,D
from pathlib import Path
import json,collections,itertools
def dy(a,b):return [x*y for x in a for y in b]
out=[]
for i,j in itertools.combinations(range(3),2):
 base=[dy(t[i],t[j])for t in Z]
 B=fmpz_mat(base);m=B.rank()
 for a in (i,j):
  b=i+j-a
  N=[];vec=[]
  for t in Z:
    K=[]
    for h in range(D[b]):
      v=[0]*D[b];v[h]=1
      K.append(dy(t[i],v)if a==i else dy(v,t[j]))
    A=fmpz_mat(base+K)
    r=A.rank();N.append(m+D[b]-r)
    if N[-1]>1:vec.append((len(N)-1,N[-1]))
  row={'pair':[i,j],'fixed_leg':a,'pair_span_dim':m,'local_dims':N,'nontrivial':vec}
  out.append(row);print(i,j,a,collections.Counter(N),vec,flush=True)
Path('binary425-D133-Q-pair-fixed-axis-spaces.json').write_text(json.dumps({'entries':out},indent=2)+'\n')
