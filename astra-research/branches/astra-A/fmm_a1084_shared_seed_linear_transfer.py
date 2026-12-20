"""Check whether two pooled width-six physical packets are linearly the same chart."""
import json
from pathlib import Path
import sympy as sp
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
a=[17,236,243,248,249,242];b=[17,242,243,245,249,248]
P=I+[x for x in a if x in b]+[236]
Q=I+[x for x in a if x in b]+[245]
out=[]
for k in 'uvw':
 A,B=[sp.Matrix([F[k][j]for j in S])for S in (P,Q)]
 QA,QB=[z[:,list(z.rref()[1])]for z in (A,B)]
 rb,piv=QA.T.rref();r=QA.cols
 d=dict(axis=k,combined_row_ranks=[r,QB.cols],shared_row_ranks=[QA[:-1,:].rank(),QB[:-1,:].rank()])
 if QA.row_join(QB).rank()==r==QB.cols:
    X=QA[list(piv),:].inv()*QB[list(piv),:]
    assert QA*X==QB and X.det()!=0
    d['exact_linear_transfer']=[[str(x)for x in q]for q in X.tolist()]
 else:
    # A row relation on one packet contradicts transfer in the given
    # literal term correspondence. This does not exclude other mappings.
    w=next(z for z in QA.T.nullspace()if any(z.T*QB))
    d['failed_relation']=[str(x)for x in w];d['image']=[str(x)for x in w.T*QB]
 print(d,flush=True);out.append(d)
with Path('FMM-A1084-widthsix-shared-slot-transfer.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
