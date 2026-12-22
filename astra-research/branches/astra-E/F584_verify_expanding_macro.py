from functools import lru_cache
from fractions import Fraction as Q
from math import log2
import contextlib,io,json
with contextlib.redirect_stdout(io.StringIO()):
    from F573_verify_cyclic_mixed_scc import STRASSEN,check_tensor
check_tensor(STRASSEN)

@lru_cache(None)
def cost(d,p):
    if d<=8:return 8**d
    if p==0:
        dd=(101*d+99)//100
        assert dd>d and 3*dd<4*d
        return min(8**d,cost(dd,1))
    half=d//2
    assert 4*(d-half)<3*d
    return min(8**d,7**half*cost(d-half,0))

w=log2(7)
a,b=Q(101,99),Q(100,99)
assert a==Q(101,100)*b and b==Q(1,2)*(1+a)
logs=[(d,log2(cost(d,0))/d,log2(cost(d,1))/d) for d in (64,128,256,512,1024,4096,8192)]
assert abs(logs[-1][1]-float(a)*w)<.005
assert abs(logs[-1][2]-float(b)*w)<.005
print(json.dumps({'Brent_eq':64,'genuine_raw_macro_growth':'101/100',
                  'rescaled_macro_factors':['303/400','2/3'],
                  'exact_relative_prices_coeff_of_log2_7':[str(a),str(b)],
                  'dyadic_exact_integer_log_summary':logs},indent=2))
