from itertools import product
import json

def rk(rows,p):
    A=[list(map(lambda x:x%p,r))for r in rows]
    if not A:return 0
    z=0
    for j in range(len(A[0])):
        i=next((k for k in range(z,len(A))if A[k][j]),None)
        if i is None:continue
        A[z],A[i]=A[i],A[z]
        t=pow(A[z][j],-1,p)
        A[z]=[(e*t)%p for e in A[z]]
        for k in range(z+1,len(A)):
            t=A[k][j]
            if t:A[k]=[(x-t*y)%p for x,y in zip(A[k],A[z])]
        z+=1
        if z==len(A):break
    return z

def cols(P):
    return [tuple(-A[i][j]for A in P for i in range(2))for j in range(2)]+[
            tuple(int(i==j)for i in range(6))for j in range(6)]

def pointbank(p):
    for j in range(4):
        for v in product(range(p),repeat=3-j):
            yield (0,)*j+(1,)+v,j

def wedge(a,v,p):
    return tuple((a[i]*v[j]-a[j]*v[i])%p for i,j in ((0,1),(0,2),(1,2)))

def tensor(u,v):
    return [a*b for a in u for b in v]

def fixture(p):
    R=[[[1,1],[0,1]],[[1,0],[1,1]],[[0,1],[1,0]]]
    S=[[[0,1],[1,1]],[[1,1],[1,0]],[[1,0],[0,1]]]
    B,C=cols(R),cols(S)
    n=2;E=[tuple(int(i==j)for i in range(3))for j in range(3)]
    def relrows(M):
        return [tuple(A[i][j]for j in range(2)) for A in ([[[1,0],[0,1]]]+M)for i in range(2)]
    def check_rel(M,labels):
        return rk([tensor(x,[int(i==b)for i in range(4)])for x,b in zip(relrows(M),labels)],p)
    assert check_rel(R,[0,0,1,1,2,2,3,3])==check_rel(S,[0,0,1,1,2,2,3,3])==8
    assert check_rel(R,[0]*8)==2
    checks=[0,0,0,0]
    for x,k in pointbank(p):
        a=[tuple((int(i==b)-x[i]*int(b==k))%p for i in range(4)if i!=k)for b in range(4)for _ in range(2)]
        W=[[wedge(u,v,p)for v in E]for u in a]
        D=[];F=[]
        for i,u in enumerate(a):
            if not any(u):V=E
            else:
                V=[]
                for w in W[i]:
                    if rk(V+[w],p)>len(V):V.append(w)
                assert len(V)==2
            D.extend(tensor(B[i],v)for v in V)
            F.extend(tensor(C[i],v)for v in V)
        Z=[[sum(B[t][z]*C[t][y]*W[t][j][k0]for t in range(8))for y,k0 in product(range(6),range(3))]for z,j in product(range(6),range(3))]
        centers=sum(not any(v)for v in a)
        assert rk(D,p)==rk(F,p)==16+centers
        assert rk(Z,p)==16-2*centers
        checks[0]+=1;checks[1]+=bool(centers);checks[2]+=2;checks[3]+=1
    return dict(p=p,points=checks[0],repeated_centers=checks[1],enlarged_injections=checks[2],wedge_ranks=checks[3])
print(json.dumps(dict(status='PASS',cases=[fixture(p)for p in (2,3,5)]),indent=2))
