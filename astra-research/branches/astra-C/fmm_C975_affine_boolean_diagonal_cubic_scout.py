from itertools import product,combinations_with_replacement

def do(p,bound,n):
    def reduce(x):return x%p if p else x
    def allowed(pt):
        x,y=pt
        return x==0 or y==0 or x==y
    def plus(a,b):return tuple(reduce(x+y) for x,y in zip(a,b))
    def beta(pt):
        x,y=pt
        return -x if x==y else 0
    values=range(p) if p else range(-bound,bound+1)
    pts=[xy for xy in product(values,repeat=2) if allowed(xy)]
    total=0
    for o in pts:
        cand=[(reduce(x-o[0]),reduce(y-o[1])) for x,y in pts if (x,y)!=o]
        def dfs(A,vals,i):
            nonlocal total
            if len(A)==n:
                total+=1
                top=reduce(sum((-1)**(n-mask.bit_count())*beta(at) for mask,at in enumerate(vals)))
                if top:return o,A,top
                return None
            for j in range(i,len(cand)):
                z=cand[j]
                q=[plus(x,z) for x in vals]
                if all(allowed(x) for x in q):
                    r=dfs(A+[z],vals+q,j)
                    if r is not None:return r
        sol=dfs([],[o],0)
        if sol is not None:return total,sol
    return total,None
for p,b in [(0,2),(0,4),(0,9),(3,0),(5,0),(7,0),(11,0)]:
 for n in (4,5):
    print(p,b,n,do(p,b,n),flush=True)
