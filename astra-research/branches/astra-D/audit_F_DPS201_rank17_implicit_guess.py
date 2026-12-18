"""Find a low-degree algebraic generator for the 24th-order char0 slice."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from collections import Counter
import json,math
from flint import nmod_mat
from sympy import Matrix, Rational, Poly, QQ, factor, symbols
from audit_F_DPS201_rank17_formal_curve import retA,T
p=65521

def f(a):a=Q(a);return a.numerator*pow(a.denominator,-1,p)%p
def R(a):return Rational(int(a.numerator),int(a.denominator)) if isinstance(a,Q) else Rational(a)

def numseries():
    B=next(h for h in json.load(open('audit_F_DPS201_rank17_formal_curve_result.json')) if h['tangent']==3)
    A,J,H=retA()
    S=[{tuple(t):Q(a)*8**(i+1) for t,a in v} for i,v in enumerate(B['series'])]
    F={ (i,k,l):[Q(int(A[i][k][l])),*[z.get((i,k,l),Q(0)) for z in S]] for i in range(len(T)) for k in range(3) for l in range(8)}
    return F

def mult(A,B):
    r=[]
    for i in range(len(A)):
        r.append(sum(A[j]*B[i-j] for j in range(i+1) if A[j] and B[i-j]))
    return r

def solve(y,da,db):
    N=len(y);xlist=[]
    U=[1]+[0]*(N-1)
    for k in range(db+1):
        for j in range(da+1):
            xlist.append((j,k,[0]*j+U[:N-j]))
        U=mult(U,y)
    assert len(xlist)<N
    P=[f(y) for i in range(N) for a,b,v in xlist for y in [v[i]]]
    M=nmod_mat(N,len(xlist),P,p)
    if M.rank()==len(xlist):return
    J=Matrix(N,len(xlist),lambda i,j:R(xlist[j][2][i]))
    V=J.nullspace()
    if not V:return
    t,z=symbols('t z');G=[]
    for r in V:
        F=sum(a*t**i*z**j for a,(i,j,v) in zip(r,xlist))
        for g,e in Poly(F,t,z,domain=QQ).factor_list()[1]:
            if not g.degree(z):continue
            u=g.as_expr()
            # Verify each irreducible factor separately up to the held order.
            T=[0]*N
            for (i,j),q in g.terms():
                A=[1]+[0]*(N-1)
                for k in range(j):A=mult(A,y)
                for n in range(i,N):T[n]+=q*R(A[n-i])
            if not any(T):G.append(str(g.as_expr()))
    return list(dict.fromkeys(G))

def main():
    F=numseries();seen=set();C=[]
    for t,c in F.items():
        z=c[0]
        u=next((x for x in c[1:] if x),None)
        if not u:continue
        y=[(a-z)/u if j==0 else a/u for j,a in enumerate(c)]
        key=tuple(y)
        if key in seen:continue
        seen.add(key)
        ht=sum(abs(a.numerator).bit_length()+a.denominator.bit_length() for a in y[:10])
        C.append((ht,t,z,u,y))
    print('unique normalized active',len(C),flush=True)
    records=[]
    sizes=sorted(((a,b) for a in range(1,8) for b in range(1,6) if (a+1)*(b+1)+2<=len(next(iter(F.values())))),
                 key=lambda x:(x[0]+x[1],x[0]*x[1],x[0],x[1]))
    for h,t,c,u,y in sorted(C)[:42]:
        for a,b in sizes:
            G=solve(y,a,b)
            if G:
                row=dict(coord=t,offset=str(c),scale=str(u),degrees=[a,b],annihilators=G,first=y[:8])
                print({k:v for k,v in row.items() if k!='first'},flush=True)
                records.append(row);break
        else:continue
        if len(records)>=15:break
    Path('audit_F_DPS201_rank17_implicit_guess_result.json').write_text(json.dumps(records,indent=2,default=str)+'\n')
if __name__=='__main__':main()
