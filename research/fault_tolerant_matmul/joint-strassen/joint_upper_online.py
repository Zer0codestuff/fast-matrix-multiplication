"""Attain the exact 65-product, two-fault bound for 4×4 over rational blocks."""
from strassen import U,V,W,F
from itertools import product,combinations
import json,random,math
N=4;H=2;R=7**H;f=2
def fold(mat,i,j):
    k=1
    for bit,u in enumerate(reversed(mat)):
        k*=u[(2*((i>>bit)&1)+((j>>bit)&1))]
    return k
def factor_tables():
    K=list(product(range(7),repeat=H))
    return [[tuple(fold([P[i] for i in seq],a,b) for a,b in product(range(N),repeat=2)) for seq in K] for P in (U,V,W)]
AA,BB,CC=factor_tables()
base=1+math.factorial(2*f)*max(sum(abs(x) for x in w) for w in CC)**(2*f)
checks=[([base**(e*i) for i in range(N)],[base**(e*N*j) for j in range(N)]) for e in range(1,2*f+1)]
images=[tuple(sum(a[i]*b[j]*t[N*i+j] for i,j in product(range(N),repeat=2)) for a,b in checks) for t in CC]+[tuple(int(i==j) for i in range(len(checks))) for j in range(len(checks))]
output=CC+[(0,)*16]*len(checks)
zero=(0,)*4
def lin(cs,xs):return tuple(sum(a*b[j] for a,b in zip(cs,xs)) for j in range(4))
def mul(a,b):
    e,f_h,g,h=b;x,y,z,w=a
    return (x*e+y*g,x*f_h+y*h,z*e+w*g,z*f_h+w*h)
def correct(A,B,op):
    p=[op(lin(u,A),lin(v,B)) for u,v in zip(AA,BB)]
    C=[lin([w[k] for w in CC],p) for k in range(16)]
    s=[]
    for i,(a,b) in enumerate(checks):
        lhs=[lin(a,A[h::N]) for h in range(N)];rhs=[lin(b,B[N*h:N*h+N]) for h in range(N)]
        d=lin([1]*N,[op(x,y) for x,y in zip(lhs,rhs)])
        s.append(lin([1,-1],[lin([x*y for x in a for y in b],C),d]))
        if i+1==f and all(z==zero for z in s):return C
    for i,j in combinations(range(len(images)),2):
        u,v=images[i],images[j]
        p,q=next((x,y) for x,y in combinations(range(len(s)),2) if u[x]*v[y]!=u[y]*v[x])
        d=u[p]*v[q]-u[q]*v[p]
        x=lin([F(v[q],d),F(-v[p],d)],[s[p],s[q]])
        y=lin([F(-u[q],d),F(u[p],d)],[s[p],s[q]])
        if all(lin([a,b],[x,y])==z for a,b,z in zip(u,v,s)):
            return [lin([1,-a,-b],[z,x,y]) for z,a,b in zip(C,output[i],output[j])]
    raise AssertionError('No correction in the sparse span')
def test():
    r=random.Random(92623);A=[tuple(r.randrange(-3,4) for _ in range(4)) for i in range(16)];B=[tuple(r.randrange(-3,4) for _ in range(4)) for i in range(16)]
    truth=[lin([1]*N,[mul(A[N*i+j],B[N*j+k]) for j in range(N)]) for i,k in product(range(N),repeat=2)]
    assert any(mul(a,b)!=mul(b,a) for a,b in zip(A,B))
    d,e=(1,3,-2,7),(4,-4,0,9)
    es=[{}, {0:d,48:e},{2:d,49:e},{52:d,53:e},{5:d,64:e},{12:d,57:e},{49:d,50:tuple(-x for x in d)}]
    got=[]
    for faults in es:
        i=[0]
        def op(a,b):
            j=i[0];i[0]+=1
            return lin([1,1],[mul(a,b),faults.get(j,zero)])
        out=correct(A,B,op)
        assert out==truth
        got.append(i[0])
    assert got[0]==57 and max(got)==65
    return {'size':N,'fault_budget':f,'base':R,'product_counts':got,'minimum_fixed_max':65,'integer_primitive_base':base,'block_algebra':'2x2 rational matrices, noncommuting'}
if __name__=='__main__':print(json.dumps(test(),indent=2))
