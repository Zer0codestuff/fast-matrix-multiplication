"""Exact proofs of the C2/C3 channel presentations of the rank-seven tensor."""
from itertools import product
from fmm_walsh_strassen import S
def perm(c): return (c[0],c[2],c[1],c[3])
D=[(a,b,perm(c)) for a,b,c in S]
def outer(forms):
    return [forms[0][i]*forms[1][j]*forms[2][k] for i,j,k in product(range(4),repeat=3)]
def add(*a): return [sum(x) for x in zip(*a)]
def mm():
    T=[0]*64
    for i,j,k in product(range(2),repeat=3):
        T[16*(2*i+k)+4*(2*k+j)+(2*j+i)]=1
    return T
def mat(A,B):return tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2)) for i,j in product(range(2),repeat=2))
def cyclic2(X,Y,Z):
    return add(*(outer((X[i],Y[j],Z[i^j])) for i,j in product(range(2),repeat=2)))
if __name__=="__main__":
    T=mm()
    assert add(*(outer(d) for d in D))==T
    tr=(1,0,0,1)
    A=((1,0,0,0),(0,0,-1,0))
    B=(tr,(0,1,1,0))
    C=((0,0,0,-1),(0,0,1,0))
    assert add(outer((tr,tr,tr)),cyclic2(A,B,C),cyclic2(B,C,A),cyclic2(C,A,B))==T
    J=(1,1,-1,0); Ji=(0,-1,1,1)
    Jstep=lambda U: tuple(mat(mat(J,F),Ji) for F in U)
    for i,j,k in [(1,2,6),(3,4,5)]:
        assert outer(Jstep(D[i]))==outer(D[j])
        assert outer(Jstep(D[j]))==outer(D[k])
        assert outer(Jstep(D[k]))==outer(D[i])
    assert Jstep(D[0])==D[0]
    print("C2 exact 64 coefficients; two C3-conjugation orbits, each exact 3×64 coefficients")
