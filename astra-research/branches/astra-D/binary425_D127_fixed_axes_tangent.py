from binary425_D116_alphaevolve_jacobian_orbit import J_cols,gauges,Z,D,S
from flint import nmod_mat
from pathlib import Path
import json,time
t=time.time();Q=list(J_cols());G=list(gauges());out=[]
for p in (101,103):
 for h in range(3):
  I=[j for j in range(len(Q))if S[h]<=j%38<S[h+1]]
  W=[Q[j]for j in range(len(Q))if not S[h]<=j%38<S[h+1]]
  r=nmod_mat(W,p).rank();s=nmod_mat([[x[i]for i in I]for x in G],p).rank()
  R={'prime':p,'fixed_axis':h,'jacobian_rank':r,'fixed_tangent_dimension':len(W)-r,'fixed_gauge_dimension':106-s,'transverse':len(W)-r-106+s}
  out.append(R);print(R,flush=True)
Path('binary425-D127-fixed-axes-tangent.json').write_text(json.dumps({'entries':out,'seconds':time.time()-t},indent=2)+'\n')
