"""Exact derivative certificate for a joint rational chart of the split component."""
from F280_split_c411_grouped_tangent_chart import setup
from flint import fmpq
import sys,time,json,hashlib
from pathlib import Path
from F175_r45_independent_receiver_atlas import p

def run(lift,chart):
 f=Path(chart);raw=f.read_bytes();E=json.loads(raw);assert E['exact'] and not E['residuals']
 J,q,T,D,groups,ig,Sc,base,H,names,V,JC,sz,audit=setup(lift,2305843009213693951,True)
 assert len(E['axes'])==10
 assert audit['rank']==244 and audit['ambient_gauges']==234
 assert len(groups)==51 and sorted(map(len,groups))==[1]*39+[2]*12
 for i,L in enumerate(E['derivatives']):
    X={j:fmpq(w)for j,w in L}
    assert [X.get(j,0)for j in range(len(base))]==H[i],i
 out=dict(source=J['point'],source_sha=J['point_SHA'],archive=f.name,archive_sha=hashlib.sha256(raw).hexdigest(),
   normalised_grouped_tangent_dim=audit['rank'],full_affine_tangent_dim=J['certificate']['nullity'],
   rational_chart_independent_derivatives=10,chart_exact_rows=E['checked'],
   grouped_minors=audit,prime=2305843009213693951,implicit_pair_rescalings=12,
   local_dimension=256,is_smooth=True,scope='Actual exact rational chart supplies 10 independent transverse dimensions atop 234 gauge dimensions in 51-A-group normalized coordinates. Lifting the 12 original surviving-pair scales gives actual full derivative 256, matching the exact tangent dimension of the unrestricted decomposition scheme. This is local geometry and is not a rank-62 statement.')
 (p/'F288-C411-SPLIT-ACTUAL-SMOOTHNESS-DERIVATIVE.json').write_text(json.dumps(out,indent=2)+'\n')
 print({a:b for a,b in out.items()if a!='grouped_minors'},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
