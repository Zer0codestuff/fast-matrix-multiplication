"""Independent blocked replay and exact coefficient ratios for completed joint-transfer archives."""
import sys,json
from pathlib import Path
from sympy import Matrix
import audit_D79_cross_group_physical as P
from audit_D81_materialize_joint_cross_group import configure
from audit_D57_common_group_missing_axis_two_shears import exact

for name in sys.argv[1:]:
    path=Path(name);K=json.loads(path.with_name(path.name.removesuffix('.txt.gz')+'-certificate.json').read_text());configure(K['basis'])
    A,B=[Matrix(x)for x in K['axes']];Gs=[A,B,P.C];I=[G.inv()for G in Gs];P.A,P.B,P.A0,P.B0=A,B,I[0],I[1];N=[]
    for U in P.T:
        w=next(v for p,v in sorted(U[0].items()) if v);M=[I[j]*Matrix(P.Q[j],P.Q[(j+1)%3],lambda a,b:U[j].get((a,b),0))*Gs[(j+1)%3]for j in range(3)];N.append((w,*M))
    assert exact(tuple(tuple(P.sparse(v)for v in S[1:])for S in N))==3136;P.N=N;P.verify(path)
