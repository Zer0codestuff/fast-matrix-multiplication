"""Conservative C134 enlargement: symmetric cubic on a 3-space + two exterior derivatives."""
from itertools import product,permutations
from functools import reduce,lru_cache
from operator import xor
from pathlib import Path
from collections import Counter
import argparse,json
from fmm_binary_cyclic_diagonal_template import bits,rankrows,map_rank
from fmm_binary_cyclic_six_simple_poles import ctor,oriented
from fmm_binary_cyclic_five_regular_models import BIL,linear
from fmm_binary_cyclic_five_mixed_transverse import contr
from fmm_binary_cyclic_residual_cubes import transpose,pack,cyc

def lin(V,x):return reduce(xor,(V[i] for i in bits(x)),0)

def packl(R,n):return sum(r<<(n*i) for i,r in enumerate(R))
def rows(X,n):return [(X>>(n*i))&((1<<n)-1) for i in range(n)]
def transpose_l(R,n):return [sum((R[i]>>j&1)<<i for i in range(n)) for j in range(n)]
def out(a,b,n=9):return sum(b<<(n*i) for i in bits(a))

def alt(a,b,z):return cyc(a,b,z)^cyc(a,z,b)

def quotient(gen):
    H={}
    def f(x):
        for j,g in H.items():
            if x>>j&1:x^=g
        return x
    for v in gen:
        q=f(v)
        if q:H[q.bit_length()-1]=q
    return f

def push(F,L,R,dim=9):
    return reduce(xor,(out(L[i],lin(R,row),dim) for i,row in enumerate(F)),0)

@lru_cache(None)
def QP(a,b):
    fn=quotient((a,b));f1=quotient((a,))
    K=[fn(1<<j) for j in range(9)]
    J=[f1(1<<j) for j in range(9)]
    return K,J

def lookup():
    Ns=[[(i,i,i)] for i in range(3)]
    Ns+=[[(i,i,j),(i,j,i),(j,i,i)] for i,j in product(range(3),repeat=2) if i!=j]
    H={}
    for t,r in product(range(2),repeat=2):
        G={}
        for k in range(512):
            T=reduce(xor,(sum(1<<(9*i+3*j+l) for i,j,l in Ns[v]) for v in bits(k)),0)
            Q=[(T>>(12*i))&7 for i in range(3)]
            B=rows(((T>>18)&511)*t,3)
            B[0]^=r
            for s in range(2):
                C=B.copy();C[0]^=s*2;C[1]^=s
                F=packl([a^b for a,b in zip(Q,C)],3)
                G.setdefault(F,[]).append((T,C,s))
        H[(t,r)]=G
    return H

@lru_cache(None)
def pull(a,b,e):
    V=(a,b,e)
    H={lin(V,i):i for i in range(8)}
    Q=quotient(V)
    return H,[Q(1<<j) for j in range(9)]

@lru_cache(None)
def null(M):
    R={};J=[]
    for i,x in enumerate(M):
        q=1<<i
        while x:
            m=x.bit_length()-1
            if m not in R:R[m]=(x,q);break
            y,z=R[m];x^=y;q^=z
        if not x:J.append(q)
    return J

def solves(V,y):
    H={};K=[]
    for i,v in enumerate(V):
        b=1<<i
        while v:
            j=v.bit_length()-1
            if j not in H:H[j]=(v,b);break
            w,r=H[j];v^=w;b^=r
        if not v:K.append(b)
    ans=0
    while y:
        i=y.bit_length()-1
        if i not in H:return []
        v,b=H[i];y^=v;ans^=b
    return [ans^lin(K,k) for k in range(1<<len(K))]

def test_assoc(T,M):
    A=[];F=[]
    for i,x in enumerate(M):
        if rankrows(A+[x])>len(A):A.append(x);F.append(i)
    n=len(F);B=[sum((M[i]>>j&1)<<k for k,j in enumerate(F)) for i in F]
    S=[]
    for i,j in product(F,repeat=2):
        L=(T>>(81*i+9*j))&511
        row=sum((L>>k&1)<<l for l,k in enumerate(F))
        o=solves(B,row)
        assert len(o)==1
        S.append(o[0])
    def mul(i,v):return reduce(xor,(S[n*i+j] for j in bits(v)),0)
    return (all(S[n*i+i]==1<<i for i in range(n)) and
            all(mul(i,S[n*j+k])==mul(k,S[n*i+j]) for i,j,k in product(range(n),repeat=3)))

def main():
    P=argparse.ArgumentParser()
    P.add_argument('--out',required=True)
    P.add_argument('--limit',type=int)
    args=P.parse_args()
    B,F0,T0=ctor();C=Counter();report=[]
    G=lookup(); B0=[transpose(1<<i) for i in range(9)]
    for ii,Z in enumerate(product(*B)):
        if args.limit is not None and ii>=args.limit:break
        S=F0^reduce(xor,Z)
        if map_rank(S,5)>4:continue
        C['diagonal_rankle4']+=1
        H0=[B[i][z] for i,z in enumerate(Z)]
        M=rows(S,9)
        for h in H0:
            for a,b in permutations(h,2):
                PP,PA=QP(a,b)
                FQ=push(M,PP,PP)
                y=0
                if FQ:
                    W=rows(FQ,9);y=next(x for x in W if x)
                    if FQ!=out(y,y):continue
                for t in (0,1):
                    if not t and linear(y):continue
                    FS=(0,) if not t else tuple((y^a0^b0) for a0,b0 in product((0,a),(0,b)) if not linear(y^a0^b0))
                    for f in FS:
                        T=M if not f else rows(S^out(f,f),9)
                        L=push(T,PP,[1<<i for i in range(9)])
                        R=push(T,PA,PP)
                        D=rows(L,9); K=rows(R,9)
                        E=next((x for x in transpose_l(D,9)+K if x),0)
                        if E and (any(x not in (0,E) for x in transpose_l(D,9)+K) or E==0):continue
                        if not t and y:
                            if E and E!=y:continue
                            E=y
                        ee=([E] if E else [v for v in range(1,512) if lin(PP,v)==v])
                        for e in ee:
                            if linear(e)!=t:continue
                            V=[a,b,e]
                            Q,PR=pull(a,b,e)
                            X=rows(push(T,[1<<i for i in range(9)],PR),9)
                            w=next((z for z in X if z),0)
                            if packl(X,9)!=out(a,w):continue
                            R0=rows(packl(T,9)^out(a,w),9)
                            F=0
                            for b0,row in zip([1<<j for j in range(9)],R0):
                                pass
                            # Read coefficients by the independent coordinate positions of the 3 columns.
                            I=[];J=[]
                            for i in range(9):
                                p=sum((v>>i&1)<<j for j,v in enumerate(V))
                                if rankrows(J+[p])>len(J):I.append(i);J.append(p)
                            assert len(I)==3
                            D0=[]
                            for j in range(3):
                                id0=next(u for u in range(8) if lin(J,u)==1<<j)
                                D0.append(Q[lin([R0[i] for i in I],id0)])
                            F=packl(D0,3)
                            for H,Bloc,s in G[(t,linear(w))].get(F,[]):
                                C['local_matches']+=1
                                M0=tuple(x^y for x,y in zip(B0,rows(push(Bloc,V,V),9)))
                                N=null(M0);nr=9-len(N)
                                parity=lin(M0,273)&273
                                if nr not in (6,7) or parity.bit_count()%2!=nr%2 or (f and nr!=6):continue
                                C['central_matches']+=1
                                U=reduce(xor,(pack(V[i//9],V[i//3%3],V[i%3]) for i in bits(H)),0)
                                W=U^cyc(a,a,w)^pack(f,f,f)
                                A0=[alt(a,b,1<<i) for i in range(9)]
                                AC=[sum(contr(T0,x)<<(81*i) for i,x in enumerate(N))^((int(linear(1<<j)))<<(81*len(N))) for j,T0 in enumerate(A0)]
                                for orient,Vt in oriented(T0,H0):
                                    U0=W^Vt
                                    target=sum(contr(U0,x)<<(81*i) for i,x in enumerate(N))^(s<<(81*len(N)))
                                    C['oriented_radical_tests']+=1
                                    for z in solves(AC,target):
                                        C['radical_survivor']+=1
                                        P0=U0^alt(a,b,z)
                                        if test_assoc(P0,M0):
                                            C['associative_survivor']+=1
                                            if len(report)<100:report.append(dict(ii=ii,bases=H0,orientation=orient,a=a,b=b,e=e,f=f,w=w,z=z,H=H,residual=hex(P0)))
        if args.limit is None and ii%10000==0:print(ii,dict(C),flush=True)
    J=dict(counts=dict(C),survivors=report,limit=args.limit)
    Path(args.out).write_text(json.dumps(J,separators=(',',':')))
    print(J,flush=True)
if __name__=='__main__':main()
