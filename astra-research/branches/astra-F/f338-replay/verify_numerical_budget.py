from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
import json
from pathlib import Path
with localcontext() as c:
    c.prec=80
    ratio=Q(2*2**16,2*10**12)
    assert ratio==Q(8192,125000000000)
    assert 3000*ratio<Q(1,1000)
    assert Q(2,10**14)*2*10**12==Q(4,100)
    assert 2**(200_000-41_504)<3**100_000<2**(200_000-41_503)
    bank_lower=-((Q('.091')-Q('.909')*Q(41_503,100_000))*Q('3.48')+Q('.08')+Q('.25'))
    assert bank_lower>Q('.666')
    assert Q('2371.25')**2*ratio<Q('.369')
    base=(D(3)/4).ln()/D(2).ln()
    bank=-((D('.091')+D('.909')*base)*D('3.48')+D('.08')+D('.25'))
    shared=D('.091')*D('3.48')/2-D('.04')
    cutoff=D('2371.25')**2*D(ratio.numerator)/D(ratio.denominator)
    enum=Q(1980)+Q(64)*Q('8.7')+40+Q(2)*Q('8.7')+20+Q(2)*Q('.091')*Q('3.48')
    assert bank>D('.666') and shared>D('.118') and cutoff<D('.369') and enum<3000
    ans=dict(status='PASS',bank=str(bank)[:32],shared=str(shared),cutoff=str(cutoff),
             enumeration_conservative_log2_per_g=str(float(enum)),table_exponent_times_u=str(float(3000*ratio)))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps(ans,sort_keys=True))
