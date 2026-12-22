from fractions import Fraction as Q
import random,json
from sympy import Matrix
from audit_D731_elementary_transport import va,vs,tkey,total,part,State

R=random.Random(741)
D=4
U=lambda i:tuple(Q(i==j) for j in range(D))
A=U(0)
def bank(states,ids,k):
    return Matrix([list(states[i][k]) for i in ids]).T
def rept(X,Y):
    return [(A,tuple(Q(v) for v in X[:,i]),tuple(Q(v) for v in Y[:,i]))
            for i in range(X.cols)]
def good(vals):
    try:
        K=[tkey(x) for x in vals]
        return len(K)==len(set(K))
    except AssertionError:return False
def rnd(d,w):return Matrix([[R.randint(-3,3) for _ in range(w)] for _ in range(d)])
def column_word(M):
    W=Matrix(M)
    reducing=[]
    for i in range(W.rows):
        v=W[i,i]
        if v==0:return None
        if v!=1:
            W[:,i]=W[:,i]/v
            reducing.append(('scale',i,i,Q(1/v)))
        for j in range(W.cols):
            if j==i:continue
            v=W[i,j]
            if v:
                W[:,j]=W[:,j]-v*W[:,i]
                reducing.append(('add',j,i,Q(-v)))
    assert W==Matrix.eye(W.rows)
    return [(t,j,i,1/z if t=='scale' else -z) for t,j,i,z in reversed(reducing)]
def path(S,ids,word):
    for typ,j,i,z in word:
        if typ=='scale':
            a,b,c=S.items[ids[j]]
            S.gauge(ids[j],(a,vs(z,b),vs(1/z,c)))
        else:
            S.move(ids[j],ids[i],0,1,z,'matrix transvection')
def invpath(word):
    return [(t,j,i,1/z if t=='scale' else -z) for t,j,i,z in reversed(word)]
def target_merge(X,Y,outside):
    K=Y.nullspace()
    assert len(K)>=2
    for _ in range(500):
        u=K[0]+R.randrange(1,20)*K[1]
        if len(K)>2:u=u+R.randrange(1,20)*K[2]
        V=u.T.nullspace()
        c=next(i for i,v in enumerate(u) if v)
        v0=Matrix.eye(len(u))[:,c]/u[c]
        if all(X*w==Matrix.zeros(X.rows,1) for w in V):continue
        vs0=[]
        vv=Matrix.hstack(*V)
        for k in range(X.cols):
            t=vv*rnd(vv.cols,1)
            vs0.append(t+(v0 if k==0 else -v0 if k==1 else 0*v0))
        G=Matrix.hstack(*vs0)
        if not G.det():continue
        YY=Y*G.inv().T
        XX=X*G
        assert YY[:,0]==YY[:,1]
        L=rept(XX,YY)
        merged=(A,va(L[0][1],L[1][1]),L[0][2])
        if good(L+outside) and good([merged]+L[2:]+outside):
            return G,L,merged
    raise AssertionError('no target')
def fixture():
    m=7
    X=rnd(D,m);Y=rnd(D,m)
    current=rept(X,Y)
    outside=rept(rnd(D,6),rnd(D,6))
    if not good(current+outside) or X.rank()!=4 or Y.rank()!=4:return None
    ids=list(range(m))
    S=State(enumerate(current+outside))
    G,L,merged=target_merge(X,Y,outside)
    I=G.inv()
    for _ in range(500):
        Z=rnd(m,m)
        w0,w1=column_word(Z),column_word(I*Z)
        if w0 is None or w1 is None:continue
        P0=State(S.items);P1=State(enumerate(L+outside))
        try:
            path(P0,ids,w0);path(P1,ids,w1)
        except AssertionError:continue
        assert all(tkey(P0.items[i])==tkey(P1.items[i]) for i in ids)
        path(S,ids,w0);path(S,ids,invpath(w1))
        assert all(tkey(S.items[i])==tkey(L[i]) for i in ids)
        before=sum(1 for _ in S.items)
        assert S.items[0][2]==S.items[1][2]
        assert total([S.items[0],S.items[1]])==total([merged])
        S.items[0]=merged;del S.items[1]
        assert good(list(S.items.values())) and len(S.items)==before-1
        assert total([*current,*outside])==total(S.items.values())
        assert all(tkey(S.items[m+i])==tkey(t) for i,t in enumerate(outside))
        return len(S.log),before,len(S.items)
    raise AssertionError('open route failed')
out=[]
for _ in range(8):
    v=fixture()
    if v:out.append(v)
print(json.dumps({'cases':out,'exact_elementary_shears':sum(a for a,_,_ in out),
                  'protected_same_fibre_outside_terms':6,'method':'independent samplers, exact Fraction validation'},
                 indent=2))
