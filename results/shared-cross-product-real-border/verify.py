from itertools import product
from fractions import Fraction

def eps(i,j,k):
    if len({i,j,k})<3: return 0
    return 1-2*((int(i>j)+int(i>k)+int(j>k))%2)

def mono(i,w=0,p=0,c=1):return {(w,i,p):c}

def pair(w):
    g=[]
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        g.extend([
           ({j:1},mono(i,w+1)|mono(k,w,1),mono(i,w)|mono(k,w+1,1,-1)),
           ({k:-1},mono(i,w+1)|mono(j,w,1),mono(i,w)|mono(j,w+1,1,-1)),
           ({k:1,j:-1},mono(i,w+1),mono(i,w)),
        ])
    return g

# Exact five-term division-free determinant tape (spectator rank-one chart).
def single(w):
    g=[
      ((1,0,0),(0,1,1),(0,-1,0)),
      ((0,1,0),(1,0,1),(1,0,0)),
      ((0,0,1),(1,-1,0),(1,1,1)),
      ((1,0,1),(0,1,0),(0,1,1)),
      ((0,1,1),(1,0,0),(-1,0,-1)),
    ]
    return [({i:v for i,v in enumerate(a) if v},
      {(w,i,0):v for i,v in enumerate(b) if v},
      {(w,i,1):v for i,v in enumerate(c) if v}) for a,b,c in g]

def tape(g,m):
    out={}
    for A,B,C in g:
        for a,(w,b,p),(v,c,q) in product(A,B,C):
            key=(w,v,a,b,c,p+q)
            out[key]=out.get(key,0)+A[a]* B[w,b,p]*C[v,c,q]
    N=0
    for w,v,a,b,c,p in product(range(m),range(m),range(3),range(3),range(3),range(3)):
        expected=(eps(a,b,c) if w==v and p==1 else 0)
        if p==2 and w%2==0 and v==w+1 and b==c and a!=b:
            expected=-eps((3-a-b),a,b)
        assert out.get((w,v,a,b,c,p),0)==expected, (m,w,v,a,b,c,p,out.get((w,v,a,b,c,p),0),expected)
        N+=1
    return N

for m in range(1,11):
    g=[x for w in range(0,m-1,2) for x in pair(w)]
    if m%2: g+=single(m-1)
    assert len(g)==(9*m+1)//2
    print(m,len(g),tape(g,m))

idx=list(product(range(3),repeat=2))
F=[[sum(eps(i,a,j)*eps(a,b,c) for a in range(3)) for j,b in idx] for i,c in idx]
# Use direct integer entry identity and invertibility determinant magnitude.
for r,(i,c) in enumerate(idx):
    for s,(j,b) in enumerate(idx):
        assert F[r][s]==int(i==c and j==b)-int(i==b and j==c)
M=[list(map(Fraction,row)) for row in F]
d=Fraction(1)
for i in range(len(M)):
    k=next(k for k in range(i,len(M)) if M[k][i])
    if i!=k:M[i],M[k]=M[k],M[i];d=-d
    p=M[i][i];d*=p
    for k in range(i+1,len(M)):
        q=M[k][i]/p
        for j in range(i,len(M)):M[k][j]-=q*M[i][j]
assert abs(d)==2
print("Koszul determinant",d)
