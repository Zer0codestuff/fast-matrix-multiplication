from itertools import product
import json

examples=coefficients=inequalities=0
for n in range(2,21):
    for m in range(2*n-1):
        t,odd=divmod(m,2)
        optimum=n*t+odd
        for d,e in product(range(m+1), repeat=2):
            pmax=min(n*d,d+n*(m-d),n*e,e+n*(m-e))
            if pmax>n*t:
                assert odd and d==e==t+1
                for mu in range(max(0,d+e-m),min(d,e)+1):
                    option=min(pmax,d+n*(e-mu),e+n*(d-mu))
                    if option>n*t:
                        assert mu==1
                        assert 1+n*(m-d)==optimum
                    inequalities+=1
            inequalities+=1
        b=n*n+2*n*m-optimum
        assert b==(n*n+3*n*(m//2)+(2*n-1)*odd)
        if m==n-1:
            assert b==((5*n*n-3*n)//2 if n%2 else 5*n*n//2-n-1)
            assert b*(n*n+1)>(2*n*n-2)*(n*n+1)+2
        if n>10: continue
        # Primitive matrix-unit pairs; verify the entire ordered quadratic table.
        factors=[((i,j),(j+t,i)) for i in range(n) for j in range(t)]
        if odd:
            factors.append(((0,2*t),(2*t,0)))
        assert len(factors)==optimum
        assert len({u for u,v in factors})==len({v for u,v in factors})==optimum
        def mult(a,b):
            return (a[0],b[1]) if a[1]==b[0] else None
        for i,(x,y) in enumerate(factors):
            for j,(u,v) in enumerate(factors):
                lhs=mult(x,v); rhs=mult(u,y)
                assert lhs==rhs==((0,0) if odd and i==j==optimum-1 else None)
                coefficients+=n*n
        examples+=1

def sq(n):
    return 3*n*n-2*n-n*((n-1)//2)-((n-1)%2)

print(json.dumps(dict(inequalities=inequalities,explicit_paired_examples=examples,
    exact_ordered_matrix_positions=coefficients,square={i:sq(i) for i in (2,3,4,5,6,8,16,32,64,152)},
    thin={k:64**2+2*64*(k-1)-64*((k-1)//2)-((k-1)%2) for k in (1,2,3,4,8,16,32)},
    scope="actual finite Segre schemes; not geometric border"),
    indent=2,sort_keys=True))
