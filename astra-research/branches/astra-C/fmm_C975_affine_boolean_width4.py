from itertools import combinations
from fractions import Fraction
from random import Random

def subsets(n,t):return [frozenset(s) for s in combinations(range(n),t)]
def signs(n):
    P,T=subsets(n,2),subsets(n,3)
    known=[frozenset()]+subsets(n,1)+P+T
    outputs=P+T
    def mob(vector, S, c):
        for j,U in enumerate(known):
            if U <= S: vector[j]+=c*((-1)**(len(S)-len(U)))
    decoder=[]
    for S in outputs:
        f=[Fraction(0)]*len(known)
        if len(S)==2:
            mob(f,S,Fraction(-1))
            for U in T:
                if S<=U:mob(f,U,Fraction(-1,2))
        else:
            mob(f,S,Fraction(1,2))
        decoder.append(f)
    left=[];right=[]
    for S in known:
        L=[];R=[]
        for U in outputs:
            bits=[int(i in S) for i in sorted(U)]
            if len(bits)==2:bits.append(0)
            weight=sum(bits); v=bits+[weight-1]
            maj=int(weight>=2)
            v=[a-maj for a in v]
            assert sum(a!=0 for a in v)<=1
            L.append(v)
            R.append([int(a!=0) for a in v])
        left.append(L);right.append(R)
    return known,outputs,decoder,left,right

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,c):return tuple(x*c for x in a)
def mult(a,b):
    return (a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],
            a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3])
def verify(n,numeric):
    known,O,W,A,B=signs(n);k=len(O);r=len(known)
    for i,wi in enumerate(W):
        assert sum(wi)==0
        assert all(sum(w for S,w in zip(known,wi) if j in S)==0 for j in range(n))
        for t in range(k):
            for d,e in ((d,d) for d in range(4)):
                assert sum(A[j][t][d]*B[j][t][e]*wi[j] for j in range(r))==int(t==i)
            # all off-diagonal lanes in a matched block vanish slotwise.
            assert all(A[j][t][d]*B[j][t][e]==0 for j in range(r) for d in range(4) for e in range(4) if d!=e)
    print(n,k,r,'matched coefficients',16*k*k)
    if not numeric:return
    rg=Random(975+n)
    Z=(0,0,0,0)
    X=[[tuple(rg.randrange(-5,6) for _ in range(4)) for i in range(4)] for t in range(k)]
    Y=[[tuple(rg.randrange(-5,6) for _ in range(4)) for i in range(4)] for t in range(k)]
    def total(xs):
        a=Z
        for x in xs:a=add(a,x)
        return a
    bank={}; actual=[]; isolated=[];swaps=0
    for j in range(r):
        first=[total(scale(X[t][a],A[j][t][a]) for a in range(4)) for t in range(k)]
        second=[total(scale(Y[t][a],B[j][t][a]) for a in range(4)) for t in range(k)]
        cross_terms=[]
        for s in range(k):
            for t in range(k):
                if s==t:continue
                for a,b in product_range():
                    c=A[j][s][a]*B[j][t][b]
                    if not c:continue
                    key=(s,a,t,b)
                    if key not in bank:
                        bank[key]=mult(X[s][a],Y[t][b])
                        swaps+=bank[key]!=mult(Y[t][b],X[s][a])
                    cross_terms.append(scale(bank[key],c))
        actual.append(add(mult(total(first),total(second)),scale(total(cross_terms),-1)))
        isolated.append(total(mult(first[t],second[t]) for t in range(k)))
    assert actual==isolated
    for t,w in enumerate(W):
        assert total(scale(x,c) for x,c in zip(actual,w))==total(mult(a,b) for a,b in zip(X[t],Y[t]))
    print('ordered noncommuting replay',k,'paid bank cards',len(bank),'wrong reversed',swaps)
def product_range():
    return ((a,b) for a in range(4) for b in range(4))
if __name__=='__main__':
    for n in range(2,8):verify(n,n in (3,4,5))
