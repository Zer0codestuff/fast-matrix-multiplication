"""Execute the full rank-313 two-fault product on 2×2 blocks modulo 2^31-1."""
from verify_two import H,p,decode
from verify import D,U,V,W
import random,json
zero=(0,)*4
def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return tuple(z%p for z in (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))
def lin(cs,xs):return tuple(sum(a*b[k] for a,b in zip(cs,xs))%p for k in range(4))
def prod(A,B,op):
    prods=[op(lin(u,A),lin(v,B)) for u,v in zip(U,V)]
    C=[lin([w[k] for w in W],prods) for k in range(63)]
    s=[]
    for j,(a,b) in enumerate(H):
        xs=[lin(a,A[h::7]) for h in range(7)];ys=[lin(b,B[9*h:9*h+9]) for h in range(7)]
        recomputed=lin([1]*7,[op(x,y) for x,y in zip(xs,ys)])
        origin=lin([a[i]*b[k] for k in range(9) for i in range(7)],C)
        s.append(lin([1,-1],[origin,recomputed]))
        if j==1 and s==[zero,zero]:break
    else:
        ds=[decode([v[k] for v in s]) for k in range(4)]
        C=[tuple((v[k]-ds[k][z])%p for k in range(4)) for z,v in enumerate(C)]
    return [C[k*7+i] for i in range(7) for k in range(9)]
if __name__=='__main__':
    r=random.Random(31011);A=[tuple(r.randrange(20) for _ in range(4)) for _ in range(49)];B=[tuple(r.randrange(20) for _ in range(4)) for _ in range(63)]
    assert mul(A[0],B[0])!=mul(B[0],A[0])
    truth=[lin([1]*7,[mul(A[7*i+j],B[9*j+k]) for j in range(7)]) for i in range(7) for k in range(9)]
    e1=(1,3,7,9);e2=(5,0,p-2,3)
    cases=[{}, {0:e1,27:e2},{7:e1,313:e2},{313:e1,321:e2},{320:e1,335:e2},{337:e1,339:e2},{17:e1,327:e2},{309:e1,318:e2},{92:e1,210:e2}]
    costs=[]
    for f in cases:
        count=[0]
        def op(x,y):
            j=count[0];count[0]+=1;return lin([1,1],[mul(x,y),f.get(j,zero)])
        assert prod(A,B,op)==truth;costs.append(count[0])
    print(json.dumps({'noncommuting_end_to_end_cases':len(cases),'actual_products':costs,'field':p},indent=2))
