from itertools import permutations, product
from pathlib import Path
import random,json
rng=random.Random(1104)

# F2[u] in F2(u), with coefficient subfield K=F2(u^2).
# Multiplication as bit polynomials. D(u^i) = 0 for even i, u^i for odd i.
def mul(x,y):
    z=0
    while y:
        if y&1:z^=x
        x<<=1;y>>=1
    return z
def der(x):
    return sum(1<<j for j in range(1,x.bit_length(),2) if x>>j&1)
def lam(x):return x^der(x)
def prod(xs):
    a=1
    for b in xs:a=mul(a,b)
    return a
def qmul(x,y,b):
    a,c=x;d,e=y
    return (mul(a,d)^mul(c,der(d))^prod((c,e,b)),
        mul(a,e)^mul(c,d)^mul(c,der(e))^mul(c,e))
def tr(x,y,z,b):return lam(qmul(qmul(x,y,b),z,b)[1])

cellcount=0; nonzero=0
for trial in range(400):
    r=rng.randint(1,5)
    b=rng.randrange(128);b=lam(b)
    beta=(1,rng.randint(1,127),rng.randint(1,127))
    x,y,z=(rng.randint(1,127) for _ in range(3))
    # kind : 0 low / 1 high; each term specifies also eps exponent and actual D-argument.
    # A field-valued spill in physical low lift is allowed and counted as a low in the scaling.
    bg=[]
    spillchoice=[rng.randrange(128) for _ in range(3)]
    for i in range(3):
        q=beta[i]
        bg.append([
            [(0,0,(rng.randrange(128),mul(q,x)))],
            [(0,0,(rng.randrange(128),mul(q,y))),(1,r,(rng.randrange(128),0))],
            [(1,0,(mul(q,z),0)),(0,r,(rng.randrange(128),spillchoice[i]))]
        ])
    actual=0
    for p in permutations(range(3)):
        for t in product(*(bg[i][j] for i,j in enumerate(p))):
            highs=sum(ti[0] for ti in t)
            assert highs<=2 # exact anchor
            val=(2-highs)*r+sum(ti[1] for ti in t)
            if val==r:
                actual^=tr(*(ti[2] for ti in t),b)
                cellcount+=1
    predicted=lam(prod((*beta,z,(mul(x,der(y))^mul(y,der(x))))))
    assert actual==predicted
    nonzero+=bool(actual)
assert nonzero>300
out={'status':'PASS','polynomial_quaternion_fixtures':400,'order_r_trace_terms':cellcount,
     'nonzero_trials':nonzero,'base':'F2[u^2] within F2[u], exact polynomial arithmetic'}
print(json.dumps(out,indent=2))
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')

