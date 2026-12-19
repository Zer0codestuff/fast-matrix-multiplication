from pathlib import Path
import json
from binary425_D109_single_axis_tangent import triple,calc,target
from binary425_D110_mixed_slot_screen import tc,insert,rem
J=json.loads(Path('binary425-D108-input-bits.json').read_bytes());R=[]
for s,P in enumerate(J['pool']):
    T=[tuple(t) for t in P['terms']];assert calc(T)==target
    cols=tc(T)
    for k,t in enumerate(T):
        base={}
        for i,X in enumerate(cols):
            if i==k:continue
            for z in X:insert(base,z)
        h=rem(base,triple(t));assert h
        b=h.bit_length()-1
        H=sum(1<<j for j in range(1600) if rem(base,1<<j)>>b&1)
        assert (H&triple(t)).bit_count()%2==1
        assert all((H&z).bit_count()%2==0 for i,X in enumerate(cols) if i!=k for z in X)
        R.append({'seed':s,'removed_slot':k,'dual_witness_hex':hex(H),'annihilated_columns':32*38,'separated_target':True})
Path('audit_D109_one_axis_dual_certificates.json').write_text(json.dumps({'shape':[4,2,5],'certificates':R},indent=2)+'\n')
print(f'{len(R)} dual certificates over F2, {len(R)*32*38} zero pairings + {len(R)} separated targets')
