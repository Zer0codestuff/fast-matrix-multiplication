"""Integer coefficient audit of the actual Pass primal and dual, incl. tensor product at epsilon=1."""
from itertools import product,combinations
from math import comb
from pathlib import Path
import json

def coeff(P,i):return P[i] if 0<=i<len(P) else 0

def polmul(P,Q):
    z=[0]*(len(P)+len(Q)-1)
    for i,x in enumerate(P):
        for j,y in enumerate(Q):z[i+j]+=x*y
    return z

def full(A,B):return polmul(A,B)
def mid(A,B):return polmul(A,B)[len(A)-1:len(B)]

def blk(a,b,c,t):
    s=a+b-1;assert c*t>=s+b
    def maps(A,vec):
        P=[vec[i*b:(i+1)*b] for i in range(c+1)];Q=vec[(c+1)*b:]
        pieces=[[coeff(Q,t*j+h) for h in range(t)] for j in range(c)]
        Enc=[[coeff(P[j],i)-coeff(P[j+1],i-t)+coeff(pieces[j],i-b) for i in range(b+t)] for j in range(c)]
        W=[polmul(A,P) for P in Enc]
        tot=[sum(coeff(W[j],i-t*j) for j in range(c)) for i in range(s+c*t)]
        Z=[tot[:s]]
        for w in W:Z.append([coeff(Z[-1],i+t)-coeff(w,i+t) for i in range(s)])
        return [v for u in Z for v in u]+tot[s:s+b]
    return maps

def cols(f,n): return [f([int(i==j) for i in range(n)]) for j in range(n)]
def transpose(C):return list(zip(*C))
def desired(A,x,a,b,c):
    return [v for i in range(c+1) for v in full(A,x[i*b:(i+1)*b])]+mid(A,x[(c+1)*b:])

def prod_balance(a,b,c,t):
    s=a+b-1;k=(c+1);n=k*b+s; m=k*s+b;nb2=0;bad=0;local=0;P=blk(a,b,c,t)
    for l in range(a):
        A=[int(i==l) for i in range(a)];X=cols(lambda z:P(A,z),n);T=cols(lambda z:desired(A,z,a,b,c),n)
        Xd=transpose(cols(lambda z:P(A[::-1],z),n));Td=transpose(cols(lambda z:desired(A[::-1],z,a,b,c),n))
        for i,j in product(range(m),range(n)):
            v=X[j][i]-T[j][i];u=Xd[i][j]-Td[i][j]
            assert not v or (i<k*s and j>=k*b)
            assert not u or (i<k*s and j>=k*b)
            bad+=bool(v)+bool(u);local+=2
        for l2 in range(a):
            B=[int(i==l2) for i in range(a)];Y=transpose(cols(lambda z:P(B[::-1],z),n));U=transpose(cols(lambda z:desired(B[::-1],z,a,b,c),n))
            # Lexical indices of (primal right, dual right) and (primal output, dual output):
            # canonical and reversed word each have total one Mid, but extents differ by role.
            Zin=[(j,k0) for j,k0 in product(range(n),range(m)) if (j>=k*b)+(k0<k*s)==1]
            Zout=[(i,l0) for i,l0 in product(range(m),range(n)) if (i>=k*s)+(l0<k*b)==1]
            for (j,k0),(i,l0) in product(Zin,Zout):
                assert X[j][i]*Y[k0][l0]==T[j][i]*U[k0][l0]
                nb2+=1
    return dict(a=a,b=b,c=c,t=t, checked_univariate_entries=local, nonzero_error_witnesses=bad, checked_balanced_coefficients=nb2)

def split_count(d):
    types=list(map(set,combinations(range(2*d),d)));z=sum(len({0,1}&J)==1 for J in types)
    assert z==2*comb(2*d-2,d-1);assert 0<z<len(types)
    return dict(d=d,types=len(types),split=z,slice_multiple_numerator=len(types)+z,slice_multiple_denominator=len(types))

if __name__=='__main__':
    audit=dict(primal_dual=[prod_balance(*z) for z in [(2,2,2,3),(2,3,3,3),(3,2,1,6),(3,3,2,4)]], nonsymmetry=[split_count(d) for d in range(2,7)])
    print(audit)
    f=Path(__file__).parent/'C-FMM-07-audit.json'
    with f.open('x') as out:json.dump(audit,out,indent=2);out.write('\n')
