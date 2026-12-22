from collections import Counter
import itertools,json
from pathlib import Path
import numpy as np
Q=Counter()
eye2=np.eye(2,dtype=np.complex128);zero=np.zeros((2,2),dtype=np.complex128)
U=np.diag([1,1j]).astype(np.complex128)
V=np.array([[1+1j,1-1j],[1-1j,1+1j]],dtype=np.complex128)/2
pauli=[np.array([[0,1],[1,0]],dtype=np.complex128), np.array([[0,-1j],[1j,0]],dtype=np.complex128), np.diag([1,-1]).astype(np.complex128)]
for i,R in enumerate(pauli):
    S=sum(A.conj().T@R@A for A in (U,V,U.conj().T,V.conj().T))/4
    assert np.array_equal(S,R*(.5 if i!=1 else 0))
    Q['exact_paired_expander_pauli_checks']+=1
A=np.block([[U,zero],[zero,U.conj()]])
B=np.block([[V,zero],[zero,V.conj()]])
P=np.block([[1j*eye2,zero],[zero,-1j*eye2]])
J=np.block([[zero,eye2],[-eye2,zero]])
I=np.eye(4,dtype=np.complex128)
for Z in (P+J,P-J):
    assert np.array_equal(Z.conj().T@Z,2*I)
    Q['exact_anticommuting_pair_norms']+=1
for Z in (A,B,P,J):
    assert np.array_equal(Z.T@J@Z,J) and np.array_equal(Z.conj().T@Z,I)
    Q['symplectic_unitary_blocks']+=1
signs=(1,1,1,-1)
T=[s*I for s in signs]+[A,B,P,J]
for h in range(1,8):
    for i,j in itertools.product(range(4),repeat=2):
        X=np.zeros((4,4),dtype=np.complex128);X[i,j]=1
        Y=sum(T[r].conj().T@X@T[r^h] for r in range(8))
        if h<4:
            assert sum(signs[r]*signs[r^h] for r in range(4))==0
            assert np.array_equal(Y,sum(T[r].conj().T@X@T[r^h]for r in range(4,8)))
        else:
            S=sum(signs[r]*T[r^h] for r in range(4))
            assert np.array_equal(Y,S.conj().T@X+X@S)
        Q['exact_shift_matrix_units']+=1
# Exact operator on all dyadic matrix units of size four; compare its RNE-free block behavior,
# then preserve a small floating-point norm estimate purely as a diagnostic.
R=[]
for i,j in itertools.product(range(4),repeat=2):
    X=np.zeros((4,4),dtype=np.complex128);X[i,j]=1
    Y=sum(Z.conj().T@X@Z for Z in T)/8
    R.append(Y.reshape(-1))
    if (i<2)!=(j<2):
        assert np.all(Y[:2,:2]==0) and np.all(Y[2:,2:]==0)
D=np.diag([1,1,-1,-1]).astype(np.complex128)
assert np.array_equal(sum(Z.conj().T@D@Z for Z in T)/8,.75*D)
R=np.array(R).T;e=I.reshape(-1)/2
S=(np.eye(16)-np.outer(e,e))@R@(np.eye(16)-np.outer(e,e))
out={'status':'PASS',**Q,'toy_zero_shift_traceless_norm_diagnostic':float(np.linalg.norm(S,2))}
print(json.dumps(out,indent=2))
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')

