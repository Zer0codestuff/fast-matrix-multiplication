"""Six arbitrary rank-one replacements, one integral, updating the 313 certificate."""
from pathlib import Path
from fractions import Fraction as Q
import json,math
from collections import Counter
import contextlib,io
import sys
D=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
 import packet_287_270_construct as X
from invariant_gauge import val3,norm
A0,B0,C0=X.A0,X.B0,X.C0
A1,A2,A5=X.A1,X.A2,X.A5
B1,B2,B5,Bp=X.B1,X.B2,X.B5,X.Bp
C1,C2,C5,Cp=X.C1,X.C2,X.C5,X.Cp
p=X.p
q=Q(1,3)
z=X.lin((q,A1),(q,A0),(-2*q,A5))
assert z and all(v.denominator==1 for i,v in z)
a=[(i,int(v)) for i,v in z]
H=X.lin((1,C1),(1,C2),(1,C5))
J=X.lin((2,C1),(2,C2),(1,C5))
N=[(Q(1,9),[A0,B0,C0]),(q,[A0,X.R(B1,B2,1,-1),C1]),
    (q,[A5,X.R(B5,B2,1,-1),C5]),(q,[p,X.R(Bp,B2,1,-1),Cp]),
    (q,[X.R(A2,A5,1,-1),B2,J]),(Q(-1),[a,B2,H])]
R=X.case[:6]
hits=X.delta(R,N)
assert len(N)==len(R)==6
assert [val3(norm(f,w)[0]) for w,f in N]==[-2,-1,-1,-1,-1,0]
G=X.T[:]
for i,r in zip(R,N,strict=True):G[i]=r
normv=[norm(f,w)[0] for w,f in G]
s=dict(local_before=X.score([X.T[i] for i in R]),local_after=X.score(N),count=len(G),
    dirty=sum(val3(w)<0 for w in normv),deficit=-sum(min(val3(w),0) for w in normv),
    denominator_profile=dict(Counter(w.denominator for w in normv)),residue_delta_touched=hits)
assert len(G)==313 and s['dirty']==35 and s['deficit']==44
P={'format':'fmm-terms-v1','shape':[7,7,9],'rank':313,'ring':'Z[1/3]','layout':'trace',
   'terms':[dict(weight=str(w),vectors=f) for w,f in G]}
path=D/'FMM-D13-313-35-dirty-scheme.json'
path.write_text(json.dumps(P,separators=(',',':'))+'\n')
(D/'FMM-D13-313-35-dirty-construct-result.json').write_text(json.dumps(dict(**s,replaced_original_ids=R,source_sha=X.h),indent=2)+'\n')
print(s)
