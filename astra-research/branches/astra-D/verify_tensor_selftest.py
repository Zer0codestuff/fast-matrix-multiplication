"""Small exact regression suite, including a forced bigint and bad-layout witness."""
from fractions import Fraction as Q
from verify_tensor import read,check
from pathlib import Path
import tempfile,json

def elementary(d,layout='trace'):
    m,n,p=d
    rows=[]
    for i in range(m):
        for j in range(n):
            for k in range(p):
                rows.append(dict(weight=1,vectors=[[[i*n+j,1]],[[j*p+k,1]],[[k*m+i if layout=='trace' else i*p+k,1]]]))
    return dict(format='fmm-terms-v1',shape=d,ring='Q',layout=layout,rank=len(rows),terms=rows)
def dump(p,z):p.write_text(json.dumps(z))
fast='./verify_u64.run'
with tempfile.TemporaryDirectory(dir='.') as tmp:
    p=Path(tmp)/'t.json'
    for mode in ('trace','product'):
        Z=elementary([2,3,4],mode);dump(p,Z);d,terms,r,l,h=read(p)
        assert not check(d,terms,'ZT',fast)['violations']
        assert not check(d,terms,'3')['violations']
        assert not check(d,terms,'4')['violations']
        d,bad,r,l,h=read(p,layout=('product' if l=='trace' else 'trace'))
        assert check(d,bad,'Q',fast)['violations']>0
    # Adversarial wrong target that vanishes mod 2^64; safe fast dispatch must refuse it.
    Z=elementary([1,1,1]);Z['terms'][0]['weight']=1+(1<<64);dump(p,Z)
    d,terms,r,l,h=read(p);R=check(d,terms,'Q',fast)
    assert R['violations']==1 and R['backend'].startswith('arbitrary')
    # Exact cancellation of enormous fractional coefficients cannot be rounded away.
    Z=elementary([1,1,1]);a=1<<200
    Z['terms'][0]['weight']=f'{a}/3';Z['terms'].append(dict(weight=f'{3-a}/3',vectors=Z['terms'][0]['vectors']))
    Z['rank']=2;dump(p,Z);d,terms,r,l,h=read(p)
    assert not check(d,terms,'Z[1/3]',fast)['violations'] and not check(d,terms,'2')['violations']
    for ring in ('Z','ZT','3'):
        try:check(d,terms,ring,fast)
        except ValueError:pass
        else:raise AssertionError('unsupported explicit ring accepted')
print('OK: both layouts; bad layout rejected; F3/mod4; 2^64 false zero blocked; bigint cancellation; denominator ring.')
