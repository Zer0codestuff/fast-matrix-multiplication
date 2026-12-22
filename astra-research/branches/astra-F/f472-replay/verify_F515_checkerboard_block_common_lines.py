"""Find an analytic rank-four certificate from the individual two-dimensional block rows."""
from pathlib import Path
from itertools import product,combinations
from hashlib import sha256
import json
p=Path(__file__).parent
P=p/'verify_F507_checkerboard_full_six.py'
Z=globals().copy();Z['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor a,i')[0],str(P),'exec'),Z)
A=Z['A'];zero=Z['H']['zero'];base=Z['B0'];H=Z['H'];J=[]
for a in range(2):
 for i in range(4):
  for j in range(4):
   if(i+j)%2!=1-a:continue
   W=[[A[k][2*i+s][2*j+r]if a==0 else A[k][2*j+r][2*i+s] for r in range(2)]for s,k in product(range(2),range(8))]
   v=next(r for r in W if any(x(*base)for x in r))
   v=Z['reduce_polys'](v)
   assert all(v[0]*w[1]==v[1]*w[0]for w in W)
   T=[[A[k][2*i+s][2*j+r]if a==0 else A[k][2*j+r][2*i+s] for k,r in product(range(8),range(2))]for s in range(2)]
   U=next((x,y)for x,y in combinations(range(16),2)if (T[0][x]*T[1][y]-T[1][x]*T[0][y])(*base))
   J.append(dict(a=a,i=i,j=j,line=v,rank2_minor=U))
 K=[]
 for i in range(2):
  for j in range(4):
   if(i+j)%2!=1-a:continue
   x,y=[next(r['line']for r in J if (r['a'],r['i'],r['j'])==(a,k,j))for k in (i,i+2)]
   q=x[0]*y[1]-x[1]*y[0]
   if q:
    c,ff=q.factor();f=[(str(w),d)for w,d in ff]
   else:f='identically zero'
   print(a,i,j,f,flush=True)
   K.append((a,i,j,f))
P=p/'verify_F515_checkerboard_block_common_lines.json'
P.write_text(json.dumps(dict(blocks=[{**r,'line':list(map(str,r['line']))}for r in J],last_blocks_line_relations=K),indent=2)+'\n')
print(sha256(P.read_bytes()).hexdigest())
