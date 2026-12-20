#!/usr/bin/env python3
"""Exact ordered ordinary multiplication over the Eisenstein integers."""
from collections import defaultdict
from itertools import product, permutations, combinations
import argparse, sys
from pathlib import Path
src=Path(__file__).resolve().parent.parent/'ultra-five-square-lifting'/'integral-lita'
sys.path.insert(0,str(src))
from lita_signed_full import add,mul,triangle,edge
from lita_signed_oneside import rpair,prove_pair,e
from lita_signed_odd_defect_square import repair
from lita_odd_global_gauge import coefficient

class E(tuple):
    __slots__=()
    trace=-1
    def __new__(cls,a=0,b=0): return tuple.__new__(cls,(a,b))
    def __add__(x,y):
        if not isinstance(y,E): y=E(y)
        return E(x[0]+y[0],x[1]+y[1])
    __radd__=__add__
    def __neg__(x):return E(-x[0],-x[1])
    def __sub__(x,y):return x+-y
    def __rsub__(x,y):return y+-x
    def __mul__(x,y):
        if not isinstance(y,E): y=E(y)
        a,b=x;c,d=y
        return E(a*c-b*d,a*d+b*c+E.trace*b*d)
    __rmul__=__mul__
    def __bool__(x): return x[0]!=0 or x[1]!=0
    def __eq__(x,y):
        if isinstance(y,E): return tuple.__eq__(x,y)
        return x[0]==y and x[1]==0
    def __ne__(x,y):return not x==y
    __hash__=tuple.__hash__
    def inverse(x):
        a,b=x
        assert a*a+E.trace*a*b+b*b==1,x
        return E(a+E.trace*b,-b)

def weights(d,kind):
    E.trace=-1
    if kind=='quad':
        E.trace=4-d
        return (E(1),)*(d-2)+(E(0,1),E(E.trace,-1))
    if kind=='eis' and d%2:
        return (E(1),)*(d//2)+(E(-1),)*(d//2-1)+(E(0,1),E(-1,-1))
    return (E(1),)*((d+1)//2)+(E(-1),)*(d//2)

def chart(n,w,anchor,pivot):
    d=len(w);N=2*d
    H=[j for j in range(N)if j!=anchor];W=w*2;sg=(1,)*d+(-1,)*d
    P=[{j:sg[j]*W[j].inverse(),anchor:-sg[j]*W[anchor].inverse()}for j in H]
    assert all(not sum(W[j]*x for j,x in p.items())for p in P)
    V=[e(j)for j in range(n*n)]
    X=[[{}if i==anchor else add(*(mul(P[k].get(j,0),e(H.index(i)*n+k))for k in range(n)if j in P[k]))
        for j in range(N)]for i in range(N)]
    M=add(*(mul(w[i],add(X[i+d][i+d],mul(-1,X[i][i])))for i in range(d)))
    q=H.index(pivot); coef=M[q*n+q]; assert coef in (1,-1)
    V[q*n+q]=add(V[q*n+q],mul(-coef,M))
    X=[[add(*(mul(c,V[k])for k,c in f.items()))for f in row]for row in X]
    C=[mul(-1,X[i][i])for i in range(d)]+[X[i+d][i+d]for i in range(d)]
    assert not add(*(mul(W[j],C[j])for j in range(N)))
    Y=[[[add(X[i+a*d][j+b*d],mul((-1)**a,C[j+b*d]))for j in range(d)]for i in range(d)]
       for a,b in product(range(2),repeat=2)]
    assert all(not Y[h][i][i]for i,h in product(range(d),(0,3)))
    row={h:[add(*(mul(w[j],Y[h][i][j])for j in range(d)))for i in range(d)]for h in (0,3)}
    col={h:[add(*(mul(w[j],Y[h][j][i])for j in range(d)))for i in range(d)]for h in (0,3)}
    defects=[[add(*(mul(w[j],add(Y[h][j][i],Y[h+2][j][i]))for j in range(d)))for i in range(d)]for h in range(2)]
    assert all(not add(*(mul(w[j],add(Y[2*h][i][j],Y[2*h+1][i][j]))for j in range(d)))for h,i in product(range(2),range(d)))
    return Y,row,col,defects,V,mul(coef,M),q

def arbitrary_pair(f,g,u,z,v,w,h0,h3,L0,L1,x,y,S):
    a,b,c,d=f
    q0,q1,q2,q3,Q=edge(f,g,u,v,h0,h3,x,y,S)
    q1=(add(q1[0],mul(x*y.inverse(),z)),q1[1],q1[2])
    q3=(add(q3[0],mul(-y*x.inverse(),w)),q3[1],q3[2])
    return (q0,q1,q2,q3,(L0,add(a,b),c),(mul(-1,L1),add(c,d),b)),Q

def make(n,w):
    d=len(w);S=sum(w);Y,r,c,L,V,M,q=chart(n,w,n,0)
    T=[]
    for I in combinations(range(d),3):
        for i,j,k in permutations(I):
            for h,(s,t) in enumerate(triangle([Y]*3,i,j,k)):
                tag='TP' if (i<j<k or k<j<i) and h%2==0 else 'TM'
                T.append((w[i]*w[j]*w[k]*s,t,(tag,)))
    tail=[]
    for i,j in permutations(range(d),2):
        f=[Y[b][i][j]for b in range(4)];g=[Y[b][j][i]for b in range(4)]
        u,z,v,t=Y[1][i][i],Y[2][i][i],Y[1][j][j],Y[2][j][j]
        x,y=w[i],w[j]
        P,Q=arbitrary_pair(f,g,u,z,v,t,add(r[0][j],c[0][i]),add(r[3][j],c[3][i]),L[0][i],L[1][i],x,y,S)
        for k,f0 in enumerate(P):
            T.extend((x*y,tuple(f0[(j+h)%3]for j in range(3)),('E',k,h,x,y))for h in range(3))
        if S!=x+y:T.append((x*y*(S-x-y),(Q,Q,Q),('C',x,y)))
    for i in range(d):
        Z,U=Y[2][i][i],Y[1][i][i]
        P=add(*(add(Y[1][i][j],Y[2][j][i])for j in range(d)if i!=j))
        Q=add(*(add(Y[1][j][i],Y[2][i][j])for j in range(d)if i!=j))
        for k,(s,t) in enumerate(((-w[i]*w[i]*w[i],(Z,P,U)),(w[i]*w[i]*w[i],(Z,U,Q)))):
            T.extend((s,tuple(t[(j+h)%3]for j in range(3)),('V',k,h,w[i]))for h in range(3))
    for i,j in product(range(3),range(n)):
        u,v=(i+1)%3,(i+2)%3
        f=[None]*3;f[i]=M
        f[u]=(V[q*n+j]if u<i else e(q*n+j))
        f[v]=(V[j*n+q]if v<i else e(j*n+q))
        tail.append((1,tuple(f)))
    return T,tail

def verify(n,T):
    # Sparse exact plane, then compare every Brent coefficient, including zeros.
    C=defaultdict(lambda:defaultdict(int))
    for w,(F,G,H) in T:
        for i,a in F.items():
            for j,b in G.items():
                k=w*a*b
                Q=C[i*n*n+j]
                for h,c in H.items():Q[h]+=k*c
    nn=n*n; live=0
    for i in range(nn):
        x,y=divmod(i,n)
        for j in range(nn):
            z,p=divmod(j,n); target=p*n+x if y==z else -1
            q={k:v for k,v in C.pop(i*nn+j,{}).items()if v}
            assert q==({target:1} if target>=0 else {}),(n,i,j,target,q)
            live+=len(q)
    assert live==n**3 and not C
    return n**6

def even(n,w,T):
    p=n-1;d=len(w);g=d-1;W=(w*2)[:n]
    J={j:i for i,j in enumerate(j for j in range(n)if j!=g)}
    r={a:-W[j]*W[g].inverse()for j,a in J.items()}
    def retain(F):
        alpha=F.get(0,0)+r[0]*F.get(n*g,0)
        L=defaultdict(int)
        for h,c in F.items():
            i,j=divmod(h,n)
            if j==g:continue
            b=J[j]
            if i==g:
                for a,x in r.items():L[a*p+b]+=c*x
            else:L[J[i]*p+b]+=c
        if alpha:
            for i in range(p):L[i*p+i]-=alpha
        return {i:c for i,c in L.items()if c}
    R=[(a,tuple(retain(F)for F in V),tag)for a,V,tag in T]
    i=next(i for i,(_,_,tag) in enumerate(R)if tag[0]=='E' and tag[1:3]==(1,1))
    Pi=R[i][1][0]
    # The reference uses the A phase of (first edge, ordinary local slot index 4).
    S=sum(w)
    def gauge(tag,phase):
        if tag[0]=='V':
            _,k,h,x=tag
            if (k,(h+phase)%3) in ((0,1),(1,2)):return S-x
        return coefficient(tag,d,S,phase) if tag[0]!='V' else 0
    A=[(a,tuple(add(F,mul(-gauge(tag,q),Pi))for q,F in enumerate(V)))for a,V,tag in R]
    B=[(int(w),tuple({j:int(x)for j,x in F.items()}for F in V))for w,V in repair(p)]
    return ([(a,V)for a,V,_ in R if all(V)]+B,[(a,V)for a,V in A if all(V)]+B)

def main():
    a=argparse.ArgumentParser();a.add_argument('n',nargs='+',type=int);a.add_argument('--verify',action='store_true');A=a.parse_args()
    for n in A.n:
        for kind in ('sign','eis','quad'):
            w=weights((n+1)//2,kind)
            T,X=make(n,w);U=[(a,V)for a,V,q in T if all(V)]+X
            print('odd',n,kind,len(T)+len(X),len(U),verify(n,U) if A.verify else None,flush=True)
            L,G=even(n,w,T)
            print('even',n-1,kind,len(L),len(G),verify(n-1,L) if A.verify else None,flush=True)
            if A.verify:
                try: print('gauge exact',n-1,kind,verify(n-1,G),flush=True)
                except AssertionError as ex:print('gauge mismatch',ex,flush=True)
if __name__=='__main__':main()
