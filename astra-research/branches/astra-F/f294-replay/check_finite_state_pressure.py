from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json

S = (F(13,10), F(9,10), F(9,10), F(9,10))

def seed():
    z=[]
    for i,k,j in product(range(2),repeat=3):
        x=2*i+j; u=2*i+k; v=2*k+j
        a=F(1,2)/S[x]
        p=tuple(a*y for y in S)
        n=tuple(val if x==y else -val for y,val in enumerate(p))
        if (i,k,j)==(0,0,0):
            z.extend((u,v,tuple(c*y for y in S)) for c in (F(128),a-128))
        else:
            z.append((u,v,p))
        z.append((u,v,n))
    return z

def check_brent(z):
    total=0
    for g in range(4):
        dx,dy=g//2,g%2
        coef=defaultdict(F)
        for u,v,w in z:
            a=(u//2^dx)*2+u%2
            b=(v//2)*2+(v%2^dy)
            for x in range(4):
                coef[a,b,x]+=w[x^g]
        for a,b,x in product(range(4),repeat=3):
            assert coef[a,b,x]==int(a%2==b//2 and a//2==x//2 and b%2==x%2)
            total+=1
    return total

def matvec(a,v):
    return [sum(ai*vi for ai,vi in zip(row,v)) for row in a]

def mm(a,b):
    b=list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in b] for row in a]

def matlist(s,pi,g,f):
    d=len(s); q=len(g)
    a=[[[F(0)]*q for _ in range(q)] for _ in range(d)]
    for x,i,t in product(range(d),range(q),range(len(pi))):
        a[x][i][f[i][t]]+=s[x^g[i]]*pi[t]
    return a

def rref_span_add(v,piv):
    v=list(v)
    for j,u in sorted(piv.items()):
        c=v[j]
        if c:
            v=[a-c*b for a,b in zip(v,u)]
    j=next((i for i,x in enumerate(v) if x),None)
    if j is None:return False
    piv[j]=[x/v[j] for x in v]
    return True

def iid_span(a,sigma):
    d=len(a); q=len(sigma)
    av=[sum(sigma[i]*a[x][i][j]/d for x in range(d) for i in range(q)) for j in range(q)]
    assert av==sigma and sum(sigma)==1 and min(sigma)>0
    piv={}; root=[F(1)]*(q+1); queue=[root]
    assert rref_span_add(root,piv)
    ok=True
    for v in queue:
        assert v[-1]==1
        if sum(x*z for x,z in zip(sigma,v[:-1]))!=1:ok=False
        for a_x in a:
            w=matvec(a_x,v[:-1])+[v[-1]]
            if rref_span_add(w,piv):
                queue.append(w)
    return ok,len(piv)

def calc_lit(z,m,g,f,root,w):
    out=F(0)
    for tt in product(range(len(z)),repeat=len(w)):
        state=root; contrib=F(1)
        for x,t in zip(w,tt):
            contrib*=abs(z[t][2][x^g[state]])/m
            state=f[state][t]
        out+=contrib
    return out

def calc_matrix(a,root,w):
    v=[F(1)]*len(a[0])
    for x in reversed(w):
        v=matvec(a[x],v)
    return v[root]

def main():
    z=seed()
    assert len(z)==17
    brent=check_brent(z)
    cs=[abs(w[0])/S[0] for _,_,w in z]
    assert all(tuple(map(abs,w))==tuple(c*s for s in S) for (_,_,w),c in zip(z,cs))
    m=sum(cs); pi=[x/m for x in cs]
    amax=max(S)*max(pi)
    assert amax<F(66,100)<1 and max(cs)==128
    big=sorted(cs)[-2:]
    assert big==[128-F(5,13),128]
    gamma=1-sum(big)/m
    assert gamma<F(1,16) and m-sum(big)<9
    # h2(gamma)+gamma*ln8 <= (7 ln2+1)/16; ln2>=1/2
    # yields ln4-H(pi) >= (9 ln2-1)/16 >=7/32.
    assert (9*F(1,2)-1)/16==F(7,32)
    C=[[S[x^g]/4 for g in range(4)] for x in range(4)]
    D=[[10*int(i==j)-F(9,4) for j in range(4)] for i in range(4)]
    I=[[int(i==j) for j in range(4)] for i in range(4)]
    assert mm(C,D)==mm(D,C)==I
    assert all(sum(row)==1 for row in C)
    K=max(sum(map(abs,col)) for col in zip(*D))
    assert K==F(29,2)

    ct=0
    for q,g in [(1,[3]),(2,[2,0]),(3,[0,3,2]),(4,[1,3,0,2])]:
        f=[[(i*(t+1)+t*t+1)%q for t in range(17)] for i in range(q)]
        a=matlist(S,pi,g,f)
        for L in (1,2):
            for root in range(q):
                for w in product(range(4),repeat=L):
                    assert calc_lit(z,m,g,f,root,w)==calc_matrix(a,root,w)
                    ct+=1

    s=(F(21,20),F(19,20))
    a=matlist(s,[F(1,2)]*2,[0,1],[[0,1],[0,1]])
    c_iid=iid_span(a,[F(1,2)]*2)
    assert c_iid[0]
    a=matlist(s,[F(9,10),F(1,10)],[0,1],[[1,1],[0,0]])
    c_non_iid=iid_span(a,[F(1,2)]*2)
    assert not c_non_iid[0]
    for x in range(2):
        assert sum(calc_matrix(a,i,(x,))/2 for i in range(2))==1
    p00=sum(calc_matrix(a,i,(0,0))/8 for i in range(2))
    assert p00==F(399,1600)<F(1,4)
    print(json.dumps(dict(status='PASS',oriented_Brent_equations=brent,
                          products=len(z),m=str(m),B_over_m=str(amax),
                          gamma=str(gamma),delta_lower='7/32',
                          C_inverse_l1=str(K),word_transfers=ct,
                          iid_fixture_span=c_iid,non_iid_fixture_span=c_non_iid,
                          non_iid_two_zero_probability=str(p00)),indent=2))

if __name__=='__main__':main()
