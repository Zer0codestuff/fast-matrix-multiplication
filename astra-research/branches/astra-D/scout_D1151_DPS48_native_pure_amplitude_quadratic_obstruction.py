#!/usr/bin/env python3
"""Check second-order test at the actual pure matched native amplitudes."""
from pathlib import Path
src=Path('verify_D1148_DPS48_actual_twelve_leaf_tangent_annihilator.py').read_text()
exec(src[:src.index('co=np.zeros')])
D=json.loads(Path('scout-D1150-DPS48-twelve-pure-sector-second-order.json').read_text())
assert D['modulus']==P and D['z']==z
R=[]
for k in D['rows']:
    s=k['i'];se=(s//16,s//4%4,s%4)
    if se[0]%2!=se[1]//2:continue
    Dd=np.einsum('ht,ht,ht->h',*(Cs[W,:,a,se[a]]for a in range(3)))%P
    assert np.all(Dd)
    Q=[pow(int(x),-1,P)for x in Dd]
    C=np.array(k['relations'],np.int64)
    r=mod(C,P).rank();assert r==11
    c=mod(np.vstack([C,Q]),P).rank()
    print(s,Dd.tolist(),c,flush=True)
    R.append(dict(s=s,amplitudes=Dd.tolist(),inverse_in_hessian_relation_span=c==r))
s=json.dumps(R,separators=(',',':'))+'\n';Path('scout-D1151-DPS48-native-pure-amplitude-quadratic-obstruction.json').write_text(s)
print(sha256(s.encode()).hexdigest())
