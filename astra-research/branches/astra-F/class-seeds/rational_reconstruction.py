#!/usr/bin/env python3
"""Verify short odd-denominator reconstructions exactly, then restore the paper basis."""
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
from random import Random
from math import gcd,lcm,prod
import sys,json,gzip
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here.parent/'km47'),str(here.parent)]
from sparse_gauge import restore,lowwords
from complete_km import sparse_counts
NAME=sys.argv[1]
file=Path(sys.argv[2])
output=here/NAME
sparse=here/(NAME+'-sparse')
D=json.loads(file.read_text())
F=D['terms']
orig=json.loads((output/'native_masks.json').read_text())['terms']
ops=json.loads((sparse/'outer_basis_ops.json').read_text())['ops']
T=[int(i%4==j//4 and j%4==k//4 and k%4==i//4) for i in range(16) for j in range(16) for k in range(16)]
res=None
for h in range(3,min(19,D['modulus'].bit_length()-1)):
    N=1<<h
    for d in (1,3,5,7,9,15,21,31,45,63,255):
        H=[[[((d*v+N//2)%N)-N//2 for v in f] for f in r] for r in F]
        A=sparse_counts(H)
        if all(a==d**3*b for a,b in zip(A,T)):
            res=(h,d,H);break
    if res is not None:break
if res is None:raise SystemExit('No rational reconstruction in this bounded search')
h,d,H=res
H=restore(H,ops)
assert all(a==d**3*b for a,b in zip(sparse_counts(H),T))
assert [[lowwords(f) for f in t] for t in H[:47]]==orig and len(H)==50
assert all(not a*b*c for a,b,c in (tuple(lowwords(f) for f in t) for t in H[47:]))
F=[[[Fraction(v,d) for v in f] for f in r] for r in H]
lines=[];weights=[]
for row in F:
    nums=[];weight=Fraction(1)
    for f in row:
        l=lcm(*(x.denominator for x in f));r=[int(l*x) for x in f];g=gcd(*r)
        weight*=Fraction(g,l);nums.append([x//g for x in r])
    vals=[weight.numerator,weight.denominator];weights.append(weight.denominator)
    for f in nums:
        pairs=[(i,x) for i,x in enumerate(f) if x]
        vals += [len(pairs),*[v for pair in pairs for v in pair]]
    lines.append(' '.join(map(str,vals)))
assert sparse_counts(F)==T
data=('FMMQ1 4 4 4 50\n'+'\n'.join(lines)+'\n').encode()
p=output/'anchored_rank50_Z_localized_FMMQ1.txt.gz'
p.write_bytes(gzip.compress(data,mtime=0))
out={'terms':[[[str(v) for v in f] for f in r] for r in F],'source':str(file.name),'modulus_for_reconstruction':N,'common_factor_denominator_used':d,'primitive_term_denominators':weights,'verified_rational_equations':len(T),'anchored_seed':NAME,'fmmq_plain_sha256':sha256(data).hexdigest()}
(output/'anchored_rank50_Z_localized_factors.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print(d,'exact over Q, anchor checked mod2; primitive denominators >1:',[(i,q) for i,q in enumerate(weights) if q>1],'SHA-256',out['fmmq_plain_sha256'])
