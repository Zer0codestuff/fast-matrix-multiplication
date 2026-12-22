"""Finite bridge from the D887 exact rational tape to the F481 ordered normalized seed."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json
p=Path(__file__).parent
P=p/'scout_F477_rank16_natural_D887_gauge_sixth_parameter.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('O=[]')[0],str(P),'exec'),H)
u=(Q(-1),)*6
V=H['frame'](u)
assert V==H['Bfix']
# The known source always has each physical rank <=2 since each core leg is
# a product of its 4x2 and 2x4 channel matrices; this replay verifies ordering.
out=p/'verify_F483_D887_ranktwo_reference_base.json'
out.write_text(json.dumps(dict(equal_ordered_normalized_coordinates=len(V),base=list(map(str,V))),indent=2)+'\n')
print(hashlib.sha256(out.read_bytes()).hexdigest())
