#!/usr/bin/env python3
"""Verify the exceptional involution's fixed quotient tensor is 2×2 matrix multiplication."""
from pathlib import Path
import itertools,json
D=Path(__file__).resolve().parent
from residual_structure import bits,system,solve,mix,rank
Q=json.loads((D/'exceptional_involution_Tate_4cube.json').read_text())
assert Q['shape']==[4,4,4]
T=Q['bits']
def mul(a,b):
    return sum((sum(T[16*i+4*j+k] for i in bits(a) for j in bits(b))&1)<<k for k in range(4))
a=next(v for v in range(1,16) if rank([mul(v,1<<j) for j in range(4)])==4)
b=next(v for v in range(1,16) if rank([mul(1<<j,v) for j in range(4)])==4)
LA=system([mul(a,1<<j) for j in range(4)]);RB=system([mul(1<<j,b) for j in range(4)])
l=[solve(LA,1<<i) for i in range(4)];r=[solve(RB,1<<i) for i in range(4)]
p=lambda x,y:mul(mix(r,x),mix(l,y))
I=mul(a,b)
assert all(p(1<<i,I)==p(I,1<<i)==1<<i for i in range(4))
viol=sum(p(p(1<<i,1<<j),1<<k)!=p(1<<i,p(1<<j,1<<k)) for i,j,k in itertools.product(range(4),repeat=3))
units=None
for e in range(1,16):
    if e==I or p(e,e)!=e:continue
    for f,g in itertools.product(range(1,16),repeat=2):
        E=[e,f,g,I^e]
        if rank(E)!=4:continue
        if all(p(E[2*i+j],E[2*k+h])==(E[2*i+h] if j==k else 0) for i,j,k,h in itertools.product(range(2),repeat=4)):
            units=E;break
    if units is not None:break
print('nonassociative basis triples',viol,'unit',I,'matrix units',units)
if units:
    S=system(units)
    L=[mix(r,v) for v in units];R=[mix(l,v) for v in units]
    Out=[solve(S,1<<i) for i in range(4)]
    for i,j in itertools.product(range(4),repeat=2):
        assert mix(Out,mul(L[i],R[j]))==(1<<(i//2*2+j%2) if i%2==j//2 else 0)
    out={'quotient_exact_Brent_M2_equations':64,'normalized_matrix_units':units,'left_input_basis_cols':L,'right_input_basis_cols':R,'output_coordinate_cols':Out,'minimum_fixed_terms_over_F2':7}
    (D/'exceptional_involution_M2_isotopy.json').write_text(json.dumps(out,indent=2)+'\n')
