"""Exact finite-field pilots for C37/C38's local and block evaluation lemmas."""
from random import Random
from itertools import accumulate
import json

P = 1009
R = Random(378015)
def rank(M):
    if not M: return 0
    M = [list(row) for row in M]
    i = 0
    for j in range(len(M[0])):
        p = next((p for p in range(i,len(M)) if M[p][j]%P), None)
        if p is None: continue
        M[p],M[i] = M[i],M[p]
        x = pow(M[i][j]%P,-1,P)
        M[i] = [v*x%P for v in M[i]]
        for k in range(i+1,len(M)):
            x = M[k][j]
            if x: M[k] = [(v-x*w)%P for v,w in zip(M[k],M[i])]
        i += 1
        if i==len(M): break
    return i

def rem(f, q):
    f = list(f)
    d = len(q)-1
    assert q[-1]
    q = [v*pow(q[-1], -1, P)%P for v in q]
    for k in range(len(f)-1,d-1,-1):
        for j in range(d):
            f[k-d+j]=(f[k-d+j]-f[k]*q[j])%P
    return f[:d]

def ce(x,y): return (x+y-1)//y

def coprime_pencil(D,j):
    # Both span a basepoint-free pencil, including the extreme moving covering.
    if j%3==0: return [0]*D+[1], [1]+[0]*D
    # q and p=q*z+1 where deg q=D-1: p-q*z=1, no finite common root,
    # and p has full degree D.
    q = [R.randrange(P) for _ in range(D-1)]+[1,0]
    return [1]+q[:-1], q

def sample_basis(n,v,mode,D):
    if mode==0:
        return [[R.randrange(P) for j in range(n)] for i in range(v)]
    if mode==1:
        units=R.sample(range(n),v)
    else:
        units=sorted(range(n),key=lambda j:(j%D,j))[:v]
    return [[int(i==j) for j in range(n)] for i in units]

def check_local():
    total=0; tight=0
    for D in range(1,11):
        for n in range(D+1, 3*D+8):
            k=ce(n,D)
            for mode in range(3):
                p,q=coprime_pencil(D,n+mode)
                v=R.randrange(1,n+1)
                V=sample_basis(n,v,mode,D)
                v=rank(V)
                stack=[[] for _ in V]
                maxr=0
                for t in range(1,k+3):
                    a=[(x+t*y)%P for x,y in zip(p,q)]
                    y=[rem(f,a) for f in V]
                    maxr=max(maxr,rank(y))
                    if t<=k:
                        for i,row in enumerate(stack): row.extend(y[i])
                assert rank(stack)==v, (D,n,mode)
                assert maxr>=ce(v,k), (D,n,v,maxr)
                total+=1
                tight+=maxr==ce(v,k)
    return dict(pencils=total,tight=tight)

def check_block():
    total=0; tight=0
    for j in range(200):
        c=R.randrange(2,7)
        a=R.randrange(3,10)
        D=[R.randrange(1,a) for _ in range(c)]
        n=[d+R.randrange(2,7) for d in D]
        offsets=[0]+list(accumulate(n))
        # Coordinate support mixture and real cross-block covectors.
        K=[[R.randrange(P) if R.randrange(5)==0 else 0
            for _ in range(offsets[-1])] for _ in range(R.randrange(1,18))]
        prefix=[rank([r[:k] for r in K]) for k in offsets]
        v=[prefix[i+1]-prefix[i] for i in range(c)]
        ps=[coprime_pencil(d,i+j) for i,d in enumerate(D)]
        # Correlate the parameters via arbitrary rank-two linear recipes.
        forms=[[R.randrange(P) for _ in range(a)] for _ in range(c)]
        rank_max=0
        for t in range(5):
            A=[R.randrange(P) for _ in range(a)]
            ratio=[sum(x*y for x,y in zip(A,l))%P for l in forms]
            polys=[[(x+y*k)%P for x,y in zip(p,q)] for (p,q),k in zip(ps,ratio)]
            img=[sum((rem(row[offsets[i]:offsets[i+1]],p)
                            for i,p in enumerate(polys)),[])
                 for row in K]
            rank_max=max(rank_max,rank(img))
        bound=sum(ce(x,ce(L,d)) for x,L,d in zip(v,n,D))
        assert rank_max>=bound,(D,n,v,rank_max,bound)
        total+=1
        tight+=rank_max==bound
    return dict(blocks=total,tight=tight)

def check_scalar():
    total=0; tight=0
    for d in range(1,200):
        for m in range(1,5*d//3+1):
            for h in range(d):
                lo=h+ce(d,ce(m,d-h))
                assert lo>=ce(d,2),(d,m,h,lo)
                total+=1
                tight+=lo==ce(d,2)
    return dict(integer_bound_cases=total,tight=tight)

if __name__=="__main__":
    print(json.dumps(dict(modulus=P,local=check_local(),block=check_block(), arith=check_scalar()),indent=2))
