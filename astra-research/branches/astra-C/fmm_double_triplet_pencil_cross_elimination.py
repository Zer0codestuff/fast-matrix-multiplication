from pathlib import Path
H=Path('fmm_double_triplet_pencil_symbolic_probe.py').read_text();i=H.index("E=[he(1,1)");exec(H[:i]);
from itertools import combinations
A=[factor(e.subs(l,0)) for e in [he(1,1),he(1,2),he(2,1),he(0,2)-he(2,0)]]
B=[factor(e.diff(l)) for e in [he(1,1),he(1,2),he(2,1),he(0,2)-he(2,0)]]
for m,n in combinations(range(4),2):print('cross',m,n,factor(A[m]*B[n]-A[n]*B[m]),flush=True)
