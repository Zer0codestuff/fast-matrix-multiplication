#!/usr/bin/env python3
'''Complete F2 rank-one locus in each 187-d full paired packet envelope.
Row-echelon DFS, with both branches iff the fixed row belongs to the
current quotient. Second run reverses both axes and swaps sides.'''
from pathlib import Path
from itertools import product
import argparse,json,time
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2103_quad_crossing_native_circuits import bx

D=36;M=(1<<D)-1

def ix(x):return (x&-x).bit_length()-1


def sparse(x):
    while x:
        h=x&-x;x^=h;yield h.bit_length()-1


def outer(x,y):return sum(y<<(D*i) for i in sparse(x))


def span(S):
    V=[0]
    for t in S:V += [z^t for z in V]
    assert len(V)==len(set(V));return V


def reverse(x):return sum(1<<(D-1-i) for i in sparse(x))


def do(E, opt):
    # The pivot order is precisely physical (row,column).
    P={}
    for x in sorted(E,key=int.bit_count,reverse=opt):
        while x:
            h=ix(x)
            if h in P:x ^= P[h]
            else:P[h]=x;break
    assert len(P)==187
    Rd=[{(h%D):v>>(D*i) for h,v in sorted(P.items()) if h//D==i} for i in range(D)]
    st=[0]*3
    ans=[]
    def go(j,V,r,u):
        st[0]+=1
        if j==D:
            assert r==0
            ans.append((u,V));return
        q=Rd[j]
        if r==0:
            go(j+1,V,0,u)
            # r=0, reducing row at b=1 equals reducing V directly.
            b=V;k=V
            while b:
                h=ix(b&M) if b&M else D
                if h==D:break
                if h not in q:break
                b^=q[h]
            if b&M==0:go(j+1,V,b>>D,u|(1<<j))
            return
        x=r
        while x&M:
            h=ix(x&M)
            if h not in q:break
            x^=q[h]
        if x&M==0:go(j+1,V,x>>D,u)
        x=r^V
        while x&M:
            h=ix(x&M)
            if h not in q:break
            x^=q[h]
        if x&M==0:go(j+1,V,x>>D,u|(1<<j))
    naive=0;dims=[]
    for i,Q in enumerate(Rd):
        V=span(list(Q.values()));st[1]+=len(V)-1;dims.append(len(Q))
        for w in V[1:]:
            u=w&M;assert u
            go(i+1,u,w>>D,1<<i)
    assert len(ans)==len(set(ans))
    return sorted(ans),st,dims


def main():
    pa=argparse.ArgumentParser();pa.add_argument('--dual',action='store_true');args=pa.parse_args()
    source,F=next(load());J=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));K=[]
    for h in range(3):K.append([[bx(F[G[j]][h])for j in Q[h][0]]for G,Q in zip(J['packets'],J['bases'])])
    R=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3;A=K[a];B=K[b];t=time.monotonic()
        E=[outer(reverse(y),reverse(x)) if args.dual else outer(x,y) for X,Y in zip(A,B) for x,y in product(X,Y)]
        Z,st,dims=do(E,args.dual)
        if args.dual:Z=sorted((reverse(y),reverse(x))for x,y in Z)
        native={(x,y)for X,Y in zip(A,B) for x,y in product(span(X)[1:],span(Y)[1:])}
        S=set(Z);assert native<=S
        extra=sorted(S-native)
        print(h,'rank-one',len(S),'native',len(native),'extra',len(extra),'counts',st,'secs',time.monotonic()-t,flush=True)
        R.append(dict(axis=h,ranks=dims,stats=st,all_dyads=Z,extra=extra))
    path=Path(f"FMM-A2106-full-paired-envelope-{'dual' if args.dual else 'fwd'}-result.json")
    with path.open('x') as out:json.dump(dict(source=source,modes=R),out,separators=(',',':'))
    if args.dual:
        T=json.load(open('FMM-A2106-full-paired-envelope-fwd-result.json'))
        assert all(x['all_dyads']==y['all_dyads'] and x['extra']==y['extra'] for x,y in zip(T['modes'],json.load(path.open())['modes']))
        print('dual=forward every ordered dyad, all three modes',flush=True)
if __name__=='__main__':main()
