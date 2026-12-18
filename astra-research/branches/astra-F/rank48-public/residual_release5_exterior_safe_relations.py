#!/usr/bin/env python3
'''Explore whether pair-exterior contraction relations alone force five simultaneous projection kills.'''
from pathlib import Path
from itertools import product
import random,json,sys
from collections import Counter
from residual_sat import CNF # initialize sibling imports

from find_rank3_completion import system
from residual_structure import rank,xor_words
D=Path(__file__).resolve().parent

def eval0(Z):
    return sum(xor_words((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in Z)<<(9*i+3*j+k) for i,j,k in product(range(3),repeat=3))

def check(A,T,limit=5000000):
    Z=A+T;B=[]
    for i in range(3):
        p,q=(i+1)%3,(i+2)%3
        G=system([sum(((t[p]>>j&1)*(t[q]>>k&1))<<i0 for i0,t in enumerate(Z)) for j,k in product(range(3),repeat=2)])
        # Quotient by known exact relations among the full vectors in mode i.
        def rem(v):
            for k,(u,s) in sorted(G.items(),reverse=True):
                if v>>k&1:v^=u
            return v
        B.append([rem(1<<j) for j in range(len(Z))])
    U=[[((z[i]<<len(Z))|B[i][j]) for j,z in enumerate(Z)] for i in range(3)]
    def add(L,v):
        k0=len(Z)
        while v>>k0:
            j=v.bit_length()-k0-1
            if L[j]:v^=L[j]
            else:
                R=list(L);R[j]=v;return tuple(R)
        return None if v else L
    O=set()
    for j in product(range(3),repeat=5):
        L=[(0,0,0)]*3
        for i,k in enumerate(j):
            S=add(L[k],U[k][i])
            if S is None:break
            L[k]=S
        else:O.add(tuple(L))
    visits=0;bad=set()
    def rec(k,L,need):
        nonlocal visits
        if not need:return True
        if len(Z)-k<need:return False
        key=k,L,need
        if key in bad:return False
        visits+=1
        if visits>limit:return None
        for i in range(3):
            S=add(L[i],U[i][k])
            if S is None:continue
            M=list(L);M[i]=S;ans=rec(k+1,tuple(M),need-1)
            if ans is not False:return ans
        ans=rec(k+1,L,need)
        if ans is False:bad.add(key)
        return ans
    for L in O:
        q=rec(5,L,5)
        if q is not False:return q,visits
    return False,visits

def main(seed,loops):
    n='4x4x4_48_201';J=json.loads((D/(n+'_release5_outer_matroid_deficiency.json')).read_text());A=[list(t) for t in J[0]['outer']];Q=eval0(A)
    rng=random.Random(seed);stats=Counter();fail=[];examples=[]
    def split(T):
        j=rng.randrange(len(T));k=rng.randrange(3);z=T[j][:];v=T[j][k]
        x=rng.choice([w for w in range(1,8) if w!=v]);z[k]=x;T[j][k]^=x;T.append(z)
    def flip(T):
        F=[(i,j,m) for i in range(len(T)) for j in range(len(T)) if i!=j for m in range(3) if T[i][m]==T[j][m]]
        if not F:return
        i,j,m=rng.choice(F);a,b=(m+1)%3,(m+2)%3
        T[i][a]^=T[j][a];T[j][b]^=T[i][b]
        T[:]=[t for t in T if all(t)]
    for i in range(loops):
        r=rng.randint(5,21);T=[t[:] for t in A]
        for k in range(100):
            if len(T)<r:split(T)
            elif len(T)>r:raise AssertionError()
            flip(T)
        while len(T)<r:split(T)
        assert len(T)==r and eval0(T)==Q
        ans,v=check(A,T,500000)
        stats[r,ans]+=1
        if ans is False and len(fail)<30:fail.append([r,T,v])
        if len(examples)<30:examples.append([r,T,ans,v])
        if (i+1)%25==0:print('checked',i+1,'nonprojectable',sum(v for (r,b),v in stats.items() if b is False),'unknown',sum(v for (r,b),v in stats.items() if b is None),flush=True)
    print('final stats',list(stats.items()),flush=True)
    (D/(n+'_release5_exterior_safe_relations_'+str(seed)+'.json')).write_text(json.dumps({'old':A,'stats':list(stats.items()),'explicit_failures':fail,'examples':examples},separators=(',',':'))+'\n')
if __name__=='__main__':main(*map(int,sys.argv[1:]))
