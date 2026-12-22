"""One unit balanced invariant gives the sharp two-budget physical pole bound."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors']
A=[47,37,21,22];B=[21,22,37,47];C=[47,37,22,21];S=[1,2,0,3]
assert sorted(A)==sorted(B)==sorted(C)==[21,22,37,47]
assert sorted(S)==list(range(4))
def mat(A,B):return [sum(A[4*i+k]*B[4*k+j]for k in range(4))for i,j in product(range(4),repeat=2)]
def at1(q,a):return [sum(c for g,c in L)for d,L in D[q][a]]
P0=[mat(mat(at1(x,0),at1(y,1)),at1(z,2))for x,y,z in zip(A,B,C)]
def tr(M):return sum(M[i]for i in range(0,16,5))
f0=tr(mat(mat(P0[0],P0[1]),P0[2]))
f1=tr(P0[3])
assert f0*f1 in (-1,1)
E=[]
for j in sorted(A):
 s=D[j]
 assert all(len({tuple(d)for d,_ in a})==1 for a in s)
 e=[sum(a[0][0][i]for a in s)for i in (1,3,5)]
 assert e==([1,0,1]if j>=32 else [0]*3)
 E.append(dict(slot=j,gap_denominator_exponents=e))
out=dict(A_slots=A,B_slots=B,C_slots=C,cycle_successor=S,integer_numerator_trace_factors=[f0,f1],integer_num_product=f0*f1,per_atom=E)
(p/'verify_F454_balanced_core_exterior_contraction.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
