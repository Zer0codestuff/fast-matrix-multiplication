from leading import *
from itertools import combinations_with_replacement
class Half(Local):
    def __init__(self,masks):
        super().__init__(tuple(63 for m in masks))
        for a,b in product(range(3),range(2)):
            live={u for i,m in enumerate(masks,1) for t,u in enumerate((b*8+i-1,b*8+4+i-1))if m&(1<<(4*a+2*b+t))}
            for A in [self.E,self.P]:
                A[a][b]=[{i:v for i,v in row.items()if i in live}for row in A[a][b]]
def C(T):return Half(T).groups()
def run(P):
    S={p:tuple(((p>>(4*a))&15).bit_count()for a in range(3))for p in P}
    A=[];out=Counter()
    for a,b,c in combinations_with_replacement(P,3):
        q=a,b,c;k=C(q)
        d=sum(math.prod(S[t][i]for i,t in enumerate(pp))for pp in permutations(q))
        out[(3*k>d)-(3*k<d)]+=1
        if 3*k<d:A.append((3*k-d,q,k,d))
    return dict(control=len(P),counts=out,best=sorted(A)[:15])
if __name__=='__main__':
    A=[p*273 for p in range(1,16)]
    print(json.dumps(run(A)),flush=True)
    # A finite intentionally sample only, not all 4095 memberships.
    from random import Random
    r=Random(76);T=sorted(set(A+r.sample(range(1,4096),55)))
    print(json.dumps(run(T)),flush=True)
