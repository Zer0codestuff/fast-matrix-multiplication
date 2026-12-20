from pathlib import Path
H=Path('fmm_double_triplet_pencil_symbolic_probe.py').read_text();i=H.index("E=[he(1,1)");exec(H[:i]);
from itertools import combinations
A=[factor(e.subs(l,0)) for e in [he(1,1),he(1,2),he(2,1),he(0,2)-he(2,0)]]
B=[factor(e.diff(l)) for e in [he(1,1),he(1,2),he(2,1),he(0,2)-he(2,0)]]
E=[cancel(A[m]*B[n]-A[n]*B[m]).as_numer_denom()[0] for m,n in combinations(range(4),2)];print('cross degrees',[Poly(e,s2,s3).total_degree() for e in E],flush=True)
H=groebner(E,s2,s3,domain=D,order='grevlex',method='f5b');print('cross GB',list(H),flush=True)
