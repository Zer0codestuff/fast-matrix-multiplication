from pathlib import Path
import json
from fractions import Fraction as F

def rank(Z,p=None):
    R=(lambda x:x%p)if p else F
    iv=(lambda x:pow(x,-1,p))if p else (lambda x:1/x)
    A=[[R(x)for x in a]for a in Z]
    k=0
    for j in range(len(A[0])):
        at=next((i for i in range(k,len(A))if A[i][j]),None)
        if at is None:continue
        A[k],A[at]=A[at],A[k];v=iv(A[k][j])
        A[k]=[R(v*x)for x in A[k]]
        for i in range(k+1,len(A)):
            u=A[i][j]
            A[i]=[R(x-u*y)for x,y in zip(A[i],A[k])]
        k+=1
        if k==len(A):break
    return k
def matrix(n,aa,bb,c,a,b):
    return [[(aa if i!=j else aa+a)if i<n and j<n else
             (bb if i!=j else bb+b)if i>=n and j>=n else
             c*int(i%n==j%n)
             for j in range(2*n)]for i in range(2*n)]

cs=0;nroots=0
for p in (2,3,5,7,11,13,17,19):
    for n in range(3,19):
        for aa,bb,c in ((1,1,1),(1,2,1),(2,3,1),(1,1,2)):
            if not (aa*bb*c)%p:continue
            R=[]
            for a in range(1,p):
                b=c*c*pow(a,-1,p)%p
                paired=(a*bb+b*aa+n*aa*bb)%p
                assert rank(matrix(n,aa,bb,c,a,b),p)==n+int(paired!=0)
                assert (paired==0)==((bb*a*a+n*aa*bb*a+aa*c*c)%p==0)
                R.append(paired==0);cs+=1
            nroots+=any(R)
# Real weighted case has no exact n-completion (negative discriminant);
# construct matches for n+1 by block swap and retain exact coefficients.
for n in range(3,15):
    A=F(1);B=F(1,n*n);C=F(1)
    assert (n*A*B)**2-4*A*B*C*C<0
    assert rank(matrix(n,A,B,C,F(1),F(1)))==n+1
    cs+=1

# Small explicit all-discard/diagonal search for the unweighted prism.
from itertools import product
search=[]
for p in (2,3,5):
    M=matrix(3,1,1,1,0,0)
    best=7;trials=0
    for mask in range(1<<6):
        I=[i for i in range(6)if mask>>i&1]
        for x in product(range(p),repeat=len(I)):
            C=[[x[a]if a==b else M[i][j] for b,j in enumerate(I)]for a,i in enumerate(I)]
            best=min(best,6-len(I)+(rank(C,p)if C else 0));trials+=1
    assert best==(3 if p==5 else 4)
    search.append(dict(p=p,cases=trials,border=best+2))
vec=0
for p in (2,3,5,7,11,13,17,19):
    for n in range(3,14):
        # unweighted quadratic a^2+n a+1.
        roots=[a for a in range(p)if (a*a+n*a+1)%p==0]
        if roots:continue
        DD=next(((x,y,z)for x,y,z in product(range(p),repeat=3)
                 if (x*x+y*y+n*x+1)%p==0 and (z*z+y*y+n*z+1)%p==0 and y*(x+z+n)%p==0),None)
        assert DD is not None
        a,b,c=DD;D=[[a,b],[b,c]];H=[[int(i==j)for j in range(2)]for i in range(2)]
        E=[[(-D[i][j]-n*H[i][j])%p for j in range(2)]for i in range(2)]
        A=[[H[i%2][j%2]+(D[i%2][j%2]if i//2==j//2 else 0)for j in range(2*n)]for i in range(2*n)]
        B=[[H[i%2][j%2]+(E[i%2][j%2]if i//2==j//2 else 0)for j in range(2*n)]for i in range(2*n)]
        gram=[A[i]+[int(i==j)for j in range(2*n)]for i in range(2*n)]+[[int(i==j)for j in range(2*n)]+B[i]for i in range(2*n)]
        assert rank(gram,p)==2*n
        vec+=1
r=dict(status='PASS',shifted_matrix_rank_checks=cs,prime_parameter_sets_with_a_root=nroots,prism_exhaustive=search,exact_even_width_gauge_checks=vec)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
