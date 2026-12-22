from itertools import product,combinations
from collections import Counter

def parity(v): return v.bit_count()%2
def basis(v):
    B={}
    for x in v:
        while x:
            t=x.bit_length()-1
            if t not in B:B[t]=x;break
            x^=B[t]
    return B
def red(x,B):
    for k in sorted(B,reverse=True):
        if x>>k&1:x^=B[k]
    return x
def wire_support(L):
    return len(basis((x>>j)&3 for x in L for j in (0,2,4)))

# Wire speed-first within each physical coordinate. Scalar blocks and trace maps
# of the full 18x18 operator then occur on an identical wire index.
F=[]
for i,j,s in product(range(3),range(3),range(2)):
    F.append(sum(int((i==j and a==b) ^ (i==b and j==a))<<(6*a+2*b+s)
                 for a,b in product(range(3),repeat=2)))
assert len(basis(F))==16
V=range(1,64)
planes={tuple(sorted((a,b,a^b))) for a,b in combinations(V,2)}
assert len(planes)==651
def cut(L,R):
    I=basis(x for x in V if all(not parity(x&y) for y in L))
    E=basis(x<<(6*k) for x in R for k in range(3))
    def Fmul(i,x):
        z=0
        for j in range(6):
            if x>>j&1:z^=F[6*i+j]
        return z
    K=len(basis(red(Fmul(i,x),E) for i in range(3) for x in I.values()))
    l,r=len(basis(L)),len(basis(R))
    assert K>=16-3*(l+r)+wire_support(L)+wire_support(R)
    return K
D=Counter(cut((a,),(b,)) for a,b in product(V,repeat=2))
assert min(D)==12
E=Counter(cut(A,()) for A in planes)
J=Counter(cut((),A) for A in planes)
assert E==J and min(E)==11
print('two one-dimensional cuts',sorted(D.items()))
print('one two-dimensional cut per side',sorted(E.items()))
assert 62*3-14*13==4
print('exact slope numerator',62,13,'rational comparison',4,39)
tape=((1,6,2),(2,5,1),(4,3,7),(5,2,6),(6,1,5))
m=4
terms=[(a,b<<(3*j),c<<(3*j)) for j in range(m) for a,b,c in tape]
N=0
for i,b,g in product(range(3),range(3*m),range(3*m)):
    assert sum(((x>>i)&(y>>b)&(z>>g)&1) for x,y,z in terms)%2==int(b//3==g//3 and len({i,b%3,g%3})==3)
    N+=1
assert (62*m+12)//13==len(terms)
print('four columns',len(terms),N)
