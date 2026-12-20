"""Finite projective small-vector scout: scaled monogenic 7-point pair palette."""
from itertools import product
from pathlib import Path
from math import gcd
import json,time,sys

def signs(N,B):
    for a in product(range(-B,B+1),repeat=N):
        if next((v for v in a if v),0)>0 and gcd(*a)==1:yield a
def run(p,B):
    la=p+2;D=(p-1)*(p+3);s=la-1
    def prod(X,Y):
        V=[0]*4
        for i,x in enumerate(X):
            for j,y in enumerate(Y):
                k=i^j;h=i&j
                V[k]+=x*y*(-3 if h&1 else 1)*(D if h&2 else 1)
        return tuple(V)
    def basis(U):
        r,b,c,d=U
        return (r+s*c,b+s*d,2*c,2*d)
    def bx(X,Y,k):
        X,Y=basis(X),basis(Y)
        L=la if k==0 else 2;R=2 if k==0 else la
        return sum((2 if i==0 else 6)*(L*X[i]*Y[i]-X[i]*Y[i+2]-X[i+2]*Y[i]+R*X[i+2]*Y[i+2])for i in range(2))
    E=list(signs(4,B));G=list(signs(3,B));a0=0;ok=[];hist={}
    for b,c,d in G:
        det=-4*(c*c+3*d*d)*(-b*b+D*d*d)*(3*b*b+D*c*c)
        if not det:continue
        X=(0,b,c,d);X2=prod(X,X);X3=prod(X2,X)
        for U in E:
            # theta's cyclic generator is the line of v, with all four powers
            # independent iff v is a unit. Check all four conjugate eigenvalues
            # by product of Galois conjugates.
            N=prod(prod(U,tuple(x*(-1 if i&1 else 1)for i,x in enumerate(U))), prod(tuple(x*(-1 if i&2 else 1)for i,x in enumerate(U)),tuple(x*(-1 if i.bit_count()%2 else 1)for i,x in enumerate(U))))
            if not N[0]:continue
            A=(U,prod(U,X),prod(U,X2),prod(U,X3));a0+=1
            r0=[bx(A[i],A[j],k)-bx(A[r],A[s],k)for i,j,r,s in ((0,2,1,1),(0,3,1,2),(1,3,2,2))for k in range(2)]
            d0=sum(x!=0 for x in r0);hist[d0]=hist.get(d0,0)+1
            if d0==0:ok.append((X,U,det,int(N[0])))
    J=dict(p=p,projective_bound=B,count=a0,solutions=ok,nonzero_histogram=hist,scope='same unit in the first two factors, rational primitive theta, all two mean slices Hankel; finite search, no general obstruction')
    Path(f'B-E35-CROWN3-CENTERED-FIELD-BOTH-HANKEL-p{p}-B{B}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k!='solutions'else len(v)for k,v in J.items()},flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
