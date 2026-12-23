import itertools as I, json
from fractions import Fraction as F

def inv_det(a):
    n=len(a)
    M=[[F(v) for v in x]+[F(i==j) for j in range(n)] for i,x in enumerate(a)]
    det=F(1)
    for i in range(n):
        k=next(k for k in range(i,n) if M[k][i])
        if i!=k:M[k],M[i]=M[i],M[k];det=-det
        v=M[i][i];det*=v;M[i]=[x/v for x in M[i]]
        for j in range(n):
            if j!=i:
                z=M[j][i];M[j]=[x-z*y for x,y in zip(M[j],M[i])]
    return [[int(v) if v.denominator==1 else v for v in x[n:]] for x in M],det

def chart(m,arity):
    n=2*m;d=n-2
    P=[tuple(int(i==j) for i in range(n)) for j in range(m)]
    Q=[tuple(int(i==m+j) for i in range(n)) for j in range(m)]
    add=lambda a,b:tuple(x+y for x,y in zip(a,b))
    A=[add(P[i],Q[i]) for i in range(1,m)]
    B=[]
    for j in range(1,m):
        b=add(P[j],Q[0])
        for i in range(1,j):b=add(b,A[i-1])
        B.append(b)
    U=list(zip((1,)*n,*A,*B,P[0]))
    C,det=inv_det(U)
    assert abs(det)==1 and all(isinstance(v,int) for row in C for v in row)
    deg=[0]+[1]*d+[2];checks=0
    for tup in I.product(range(n),repeat=arity):
        pvals=[1]*n
        for i in tup:pvals=[u*row[i] for u,row in zip(pvals,U)]
        k=sum(deg[i] for i in tup)
        rad=[i for i in tup if i]
        for j in range(n):
            value=sum(v*w for v,w in zip(C[j],pvals))
            e=2+k-deg[j]
            target=0
            if len(rad)==0:target=int(j==0)
            elif len(rad)==1:target=int(j==rad[0])
            elif len(rad)==2 and max(rad)<=d:
                target=int(abs(rad[0]-rad[1])==m-1 and j==n-1)
            assert (value if e==2 else 0)==target and (e>=2 or value==0)
            checks+=3
    return checks
edges=[(0,1),(0,2),(2,3),(0,4),(4,5),(5,6),(6,7)]
B=[[2*int(i==j)-int((i,j) in edges or (j,i) in edges) for j in range(8)] for i in range(8)]
pivots=[int(inv_det([row[:d] for row in B[:d]])[1]) for d in range(1,9)]
assert pivots[-1]==1 and min(pivots)>0
N=[0,0]
for v in I.product(range(2),repeat=8):
    N[(sum(v)-sum(v[i]*v[j] for i,j in edges))%2]+=1
assert N==[136,120]
out={'E8_principal_minors':pivots,'E8_binary_quadratic_counts':N,
     'integral_chart_coefficients':[chart(2,3),chart(3,3),chart(5,2)],
     'power_signature_differences':[8**r for r in range(1,13)]}

def native_i(d,m):
    D=d+2
    readers=[[{0:1}]+[{1:int(i==j)} for j in range(d)]+[{}] for i in range(d)]
    readers.extend([[{0:1}]+[{}]*(d+1),[{0:1}]+[{2:-1}]*d+[{3:1}]])
    outputs=[[{}]+[{2:int(i==j)} for j in range(d)]+[{1:1}] for i in range(d)]
    outputs.extend([[{3:1}]+[{2:-1}]*d+[{0:-1,1:-d}],[{}]*(d+1)+[{0:1}]])
    def mul(a,b):
        u={}
        for i,k in a.items():
            for j,l in b.items():
                if i+j<=3:u[i+j]=u.get(i+j,0)+k*l
        return u
    tests=0
    for tup in I.product(range(D),repeat=m):
        prod=[]
        for i in range(D):
            u={0:1}
            for c in tup:u=mul(u,readers[i][c])
            prod.append(u)
        nz=[c for c in tup if c]
        result=0 if not nz else nz[0] if len(nz)==1 else D-1 if len(nz)==2 and nz[0]==nz[1]<D-1 else None
        for j in range(D):
            v=[0]*4
            for i in range(D):
                for k,c in mul(prod[i],outputs[i][j]).items():v[k]+=c
            assert v==[0,0,0,int(result==j)]
            tests+=4
    return tests
out['positive_unit_chart_prefix_checks']=[native_i(1,3),native_i(3,3),native_i(8,2)]

print(json.dumps(out,sort_keys=True,indent=2))
