from collections import Counter
from pathlib import Path
from itertools import product
import json
import numpy as np
Q=Counter()
def bit(a,i):return a>>i&1
def parity(a):return a.bit_count()&1
def sigma(a):return (-1)**(bit(a,0)*bit(a,2)+bit(a,1)*bit(a,3)+bit(a,4)*bit(a,5))
C={a for a in range(64)if a&3==0}
for b in range(1,64):
    count=Counter(sigma(a)*sigma(a^b) for a in range(64) if a not in C and a^b not in C)
    assert count[1]>=16 and count[-1]>=16
    Q['nonzero_shift_checks']+=1
I=np.eye(2,dtype=np.complex128);zero=np.zeros((2,2),dtype=np.complex128)
Xs=np.array([[0,1],[1,0]],dtype=np.complex128)
Ys=np.array([[0,-1j],[1j,0]],dtype=np.complex128)
Zs=np.diag([1,-1]).astype(np.complex128)
J=np.block([[zero,I],[-I,zero]])
P=np.block([[1j*I,zero],[zero,-1j*I]])
II=np.eye(4,dtype=np.complex128)
E=[]
for V in (I,Xs,Ys,Zs):
    W=np.block([[V,zero],[zero,V.conj()]])
    for a,b in product((II,J),(II,P)):
        E.append(a@W@b)
D=[None]*64
for a,M in zip(sorted(C),E):D[a]=M
for a in range(64):
    if D[a] is None:D[a]=sigma(a)*II
for M in D:
    assert np.array_equal(M.conj().T@M,II) and np.array_equal(M.T@J@M,J)
    Q['exact_gaussian_integer_symplectic_unitary_checks']+=1
for i,j in product(range(4),repeat=2):
    A=np.zeros((4,4),dtype=np.complex128);A[i,j]=1
    B=sum((M.conj().T@A@M for M in D))
    assert np.array_equal(B,48*A+4*int(i==j)*II)
    Q['zero_shift_depolarization_matrix_units']+=1
# Exact Fourier routings. H0 is unnormalized Walsh, and the sparse U* word
# is H0 D H0 / 64. Use bounded Gaussian integer arithmetic, with no numerical eigensolvers.
H=np.array([[(-1)**parity(a&b) for b in range(64)]for a in range(64)],dtype=np.int64)
assert np.array_equal(H@H,64*np.eye(64,dtype=np.int64))
D=np.array(D)
U=np.einsum('ax,xij,xb->aibj',H,D,H)
assert np.max(np.abs(U))<=64
samples=[(0,0,0),(1,3,7),(15,5,11),(39,7,30),(63,4,0),(32,1,1)]
for h,i,j in product(range(64),range(4),range(4)):
    # Block D0 at location h and coordinate matrix unit Eij.
    # Pinch U* D0 U directly using U's spectral sum, then Walsh back.
    Y=np.zeros((4,4),dtype=np.complex128);Y[i,j]=1
    if (h,i,j) not in [(a,b%4,c%4)for a,b,c in samples]:continue
    OU=U[h,:,:,:]
    directly=np.einsum('ibj,ik,kbl->bjl',OU.conj(),Y,OU)
    coeff=np.einsum('b,bij->ij',H[h],directly)
    # diagonal block sum after going back through H; independently equal
    # to 64 times the sum over conjugating D_x,D_{x+h} weighted by row h of H.
    for q in (0,1,2,7,19,31,63):
        coeff=np.einsum('b,bij->ij',H[q],directly)
        expected=64*sum(H[h,q]*(D[x].conj().T@Y@D[x^q]) for x in range(64))
        assert np.array_equal(coeff,expected)
        Q['exact_walsh_routing_matrix_identities']+=1
Q['status']='PASS'
print(json.dumps(dict(Q),indent=2))
Path(__file__).with_name('result.json').write_text(json.dumps(dict(Q),indent=2)+'\n')

