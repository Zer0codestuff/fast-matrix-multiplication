from pathlib import Path
from itertools import product
import json, hashlib
P=Path(__file__).resolve().parent
src=P.parent.parent/'astra-D'/'verify-D1034-DPS48-pinned-Eisenstein48.json'
raw=src.read_bytes()
sha=hashlib.sha256(raw).hexdigest()
assert sha=='6a6049d127a8297d2d493fa9f7b72cd26cd0be689f25c19f88fc8a53182f1ff9'
A=json.loads(raw)['slot_factors']
assert len(A)==48 and all(len(t)==3 and all(len(v)==16 for v in t) for t in A)
assert all(type(a)==type(b)==int for t in A for v in t for a,b in v)
assert all(any(a or b for a,b in v) for t in A for v in t)
M=max(abs(x) for t in A for v in t for c in v for x in c)
# Coefficients of x^j for 48 triple products <= 48*C(3,j)*M^3.
# After x^2=-1-x, x^3=1, and subtracting the 0/1 target:
# |c0| <= 240 M^3+1; |c1| <= 288 M^3. Unique lifting from evaluation below.
D=288*M**3+1
base=4*D
modulus=base**2+base+1
assert D<(base//2) and D*(1+base)<modulus
V=[[[a+b*base for a,b in v] for v in t] for t in A]
F=[[[((a&1)|((b&1)<<1)) for a,b in v] for v in t] for t in A]
assert all(any(v) for t in F for v in t)
M4=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
for a,b,c in product(range(16),repeat=3):
    i,j=divmod(a,4);j2,k=divmod(b,4);k2,i2=divmod(c,4)
    want=int(i==i2 and j==j2 and k==k2)
    assert (sum(t[0][a]*t[1][b]*t[2][c] for t in V)-want)%modulus==0, (a,b,c)
    acc=0
    for t in F:acc^=M4[M4[t[0][a]][t[1][b]]][t[2][c]]
    assert acc==want, (a,b,c)
out={'status':'PASS','source_sha256':sha,'active_Eisenstein_terms':48,'active_F4_terms':48,
     'exact_integer_ring_coefficients':4096,'direct_F4_coefficients':4096,
     'maximum_coordinate':M,'certified_coeff_bound':D,'evaluation_base':base,'modulus':modulus}
print(json.dumps(out,indent=2))
(P/'result.json').write_text(json.dumps(out,indent=2)+'\n')

