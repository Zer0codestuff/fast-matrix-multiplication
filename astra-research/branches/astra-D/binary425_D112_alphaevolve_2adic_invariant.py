"""Public rank32 scheme: invariant integrality obstruction for its global physical gauge orbit only."""
from pathlib import Path
import json
from fractions import Fraction
from audit_D107_public_M425_upper32 import scheme,trans
def mm(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)]for row in A]
def rows(u,a,b):return [u[i*b:(i+1)*b]for i in range(a)]
out=[]
for r,(u,v,w) in enumerate(scheme):
    U,V,W=rows(u,2,4),rows(v,4,5),rows(w,5,2)
    D=mm(mm(U,V),W); tr=D[0][0]+D[1][1];det=D[0][0]*D[1][1]-D[0][1]*D[1][0]
    out.append({'slot':r,'trace':str(tr),'determinant':str(det),'trace_non_2_integral':tr.denominator%2==0,'determinant_non_2_integral':det.denominator%2==0})
Path('binary425-D112-alphaevolve-2adic-invariant.json').write_text(json.dumps({'entries':out,'trace_obstruction_count':sum(x['trace_non_2_integral'] for x in out),'determinant_obstruction_count':sum(x['determinant_non_2_integral'] for x in out)},indent=2)+'\n')
print(out)
