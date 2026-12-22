"""Verification-only integer pivot replay using both independently parsed stock and portal."""
from pathlib import Path
from fractions import Fraction as Q
import collections as co,itertools as it,json,gzip
def load(path):
    R=[]
    with gzip.open('A1236/portal_input/'+path,'rt')as f:
        assert f.readline().split()==['FMMQ1','6','6','6','153']
        for L in f:
            a=list(map(int,L.split()));w=Q(a[0],a[1]);k=2;U=[]
            for j in range(3):
                n=a[k];k+=1;V={}
                for b in range(n):
                    t,c=a[k:k+2];k+=2
                    V[t]=Q(c)*(w if not j else 1)
                U.append(V)
            assert k==len(a)
            R.append(U)
    return R
def add(A,B,c):
    for i,v in B.items():
        w=A.get(i,0)+c*v
        if w:A[i]=w
        else:A.pop(i,None)
def canonical(F):
    p=[V[min(V)]for V in F];z=p[0]*p[1]*p[2]
    return (z,tuple(tuple(sorted((k,v/c)for k,v in V.items()))for c,V in zip(p,F)))
def stock_agrees(Stock,Portal):
    X=[[U.copy()for U in F]for F in Stock]
    F,V=X[128],X[31];r=min(F[0]);c=F[0][r]/V[0][r]
    assert c==1 and F[0]==V[0]
    add(F[1],V[1],1);add(V[2],F[2],-c)
    assert list(map(canonical,X))==list(map(canonical,Portal))
def elim(A,pivots):
    # Row-oriented elimination independent of the integer certificate generator.
    M=co.defaultdict(dict)
    for j,D in A.items():
        for i,v in D.items():
            assert v.denominator==1
            if v:M[i][j]=v.numerator
    for i,j,z in pivots:
        P=M.pop(i);x=P.pop(j);assert x==z and abs(x)==1
        for k,C in M.items():
            q=C.pop(j,0)
            if q:add(C,P,-q*x)
    return not any(M.values())
def koszul(S,I,R,h):
    a,b=(h+1)%3,(h+2)%3;D=co.defaultdict(dict)
    J=dict(zip(it.combinations(range(3),2),range(3)))
    for i in I:
        for x,y,z in it.product(range(3),repeat=3):
            c=S[i][h].get(R[h][x],0)*S[i][a].get(R[a][y],0)*S[i][b].get(R[b][z],0)
            if c:
                for p in range(3):
                    if x!=p:add(D[3*p+y],{3*J[tuple(sorted((p,x)))]+z:c},1 if x<p else -1)
    return D
def main():
    S=load('portal9.fmm.gz');B=load('stock.fmm.gz');stock_agrees(B,S)
    for F in S:
        u,v=F[1][min(F[1])],F[2][min(F[2])]
        F[0]={k:w*u*v for k,w in F[0].items()}
        F[1]={k:w/u for k,w in F[1].items()};F[2]={k:w/v for k,w in F[2].items()}
    H=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))
    G=[];C=co.Counter()
    for Z in H['packet_basis']:
        I=Z['I'];G.append(I);B0=Z['bases'];Q0=[];d=0
        for h,R in enumerate(Z['ranks']):
            assert [j for i,j,k in R]==B0[h]
            assert elim({i:S[i][h]for i in I},R)
            Q0.append([i for i,j,k in R]);d=max(d,len(R));C['marginal_bases']+=1
        if d<len(I):
            assert len(I)==4 and all(len(R)==3 for R in Q0)
            for h,R in Z['koszul']:
                # full rank need not be checked, only the stated first seven unit pivots.
                V=koszul(S,I,Q0,h);elim(V,R)
                if len(R)>=7:d=4
            C['rank4']+=1
        assert d==len(I)
    assert len(set(it.chain.from_iterable(G)))==153==sum(map(len,G))
    seen=set()
    for h,a,b,R in H['disjoint']:
        assert 0<=h<3 and a<b
        B0=H['packet_basis'][a]['bases'][h]+H['packet_basis'][b]['bases'][h]
        assert len(R)==len(B0) and elim({i:S[i][h]for i in B0},R)
        seen.add((h,a,b))
    assert seen==set((h,a,b)for h in range(3)for a,b in it.combinations(range(len(G)),2))
    C['disjoint']=len(seen)
    for h,Z,R in H['grid']:
        a,b=(h+1)%3,(h+2)%3
        assert Z==[[i,j]for X in H['packet_basis']for i,j in it.product(X['bases'][a],X['bases'][b])]
        M={k:{36*i+j:u*v for i,u in S[x][a].items()for j,v in S[y][b].items()}for k,(x,y)in enumerate(Z)}
        assert len(R)==len(M) and elim(M,R);C['grid']+=1
    print('independent all-fields certificates',dict(C),'same stock via explicit flip',flush=True)
if __name__=='__main__':main()
