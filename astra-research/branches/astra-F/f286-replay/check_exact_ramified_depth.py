"""Exact different indices and exact literal minimizers for F286."""
from fractions import Fraction as F
import itertools as it
import json
from math import ceil, comb, floor, gcd
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f284-replay'))
from check_ramified_bias import valuation, H, rank, hom_filter, power, vp, scale, mul, rem
from check_projective_depth import split


def add(a,b):
    v=[0]*max(len(a),len(b))
    for arr in (a,b):
        for i,x in enumerate(arr):v[i]+=x
    return v


def polydiv(a,b):
    a=list(a)
    out=[0]*(len(a)-len(b)+1)
    assert b[-1]==1
    for i in range(len(a)-1,len(b)-2,-1):
        k=i-len(b)+1
        z=a[i]
        out[k]=z
        for j,c in enumerate(b):a[k+j]-=z*c
    assert not any(a)
    return out


def folded(n):
    if n==0:return [1]
    a,b=[1],[-1,1]
    for _ in range(1,n):a,b=b,add([0]+b,[-x for x in a])
    return b


def poly_shift(f,s):
    z=[0]*len(f)
    for i,x in enumerate(f):
        for j in range(i+1):
            z[j]+=x*comb(i,j)*s**(i-j)
    return z


def top(p,k):
    return poly_shift(polydiv(folded((p**k-1)//2),folded((p**(k-1)-1)//2)),-2)


def root_teich(p,g,N):
    x=g
    M=p
    for _ in range(1,N):
        x=next(x+j*M for j in range(p) if pow(x+j*M,p-1,M*p)==1)
        M*=p
    return x


def tame_pi(p,k,f,N):
    c=(p-1)//2
    P=p**N
    g=next(g for g in range(1,p) if len({pow(g,j,p) for j in range(p-1)})==p-1)
    a=root_teich(p,g,k)
    omega=root_teich(p,g*g%p,N)
    S=[[2],[2,-1]]
    for i in range(2,p**k):
        S.append([int(x)%P for x in rem(add(mul([2,-1],S[-1]),[-z for z in S[-2]]),f)])
    pi=[0]*(len(f)-1)
    for j in range(c):
        i=pow(a,j,p**k)
        pi=[int(x)%P for x in add(pi,scale(add([2],[-x for x in S[i]]),pow(omega,-j,P)))]
    return [int(x)*pow(c,-1,P)%P for x in pi]


def det(A):
    A=[list(row) for row in A]
    n=len(A)
    v=1; sign=1
    for k in range(n-1):
        j=next((i for i in range(k,n) if A[i][k]),None)
        if j is None:return 0
        if j!=k:
            sign=-sign;A[k],A[j]=A[j],A[k]
        u=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                z=A[i][j]*u-A[i][k]*A[k][j]
                assert z%v==0
                A[i][j]=z//v
            A[i][k]=0
        v=u
    return sign*A[-1][-1]


def det_v(A,p,N):
    A=[list(map(int,row)) for row in A]
    n=len(A)
    P=p**N
    total=0
    for k in range(n):
        best,rr,cc=min((vp(A[i][j],p),i,j) for i in range(k,n) for j in range(k,n))
        assert best!=float('inf')
        best=int(best)
        total+=best
        assert total<N
        A[k],A[rr]=A[rr],A[k]
        for row in A:row[k],row[cc]=row[cc],row[k]
        d=p**best
        assert A[k][k]%d==0
        inv_p=pow(A[k][k]//d,-1,P//d)
        for i in range(k+1,n):
            assert A[i][k]%d==0
            cp=(A[i][k]//d)*inv_p%(P//d)
            for j in range(k,n):
                A[i][j]=(A[i][j]-cp*A[k][j])%P
            assert not A[i][k]
    return total


def delta(p,e,c,w,j):
    return F((j-1)*(e-1)+w*(gcd(j,c)-1)+(w-1)*int(j%p==0),e)


def ppow(pi,n,f):
    if n<0:
        assert pi==[0,1] or pi==[0,1]+[0]*(len(f)-3)
        return power(scale(f[1:],F(-1,f[0])),-n,f)
    return rem(power(pi,n,f),f)


def check_indices(p,c,w,f,pi,N):
    e=c*w
    P=p**N
    vv=ppow(pi,0,f)
    ps=[vv]
    for j in range(e):
        vv=[int(x)%P for x in rem(mul(vv,pi),f)]
        ps.append(vv)
    for j in range(1,e):
        t=[int(x)%P for x in add(ps[j],ps[j+1])]
        assert valuation(t,p,e)==F(j,e)
        xs=[ps[0]]
        for k in range(e-1):
            xs.append([int(x)%P for x in rem(mul(xs[-1],t),f)])
        d=det_v(xs,p,N)
        assert F(2*d,e)==delta(p,e,c,w,j),(p,e,j,d,delta(p,e,c,w,j))
    return e-1


def opt(p,e,c,w):
    m=2*e-1
    best=None
    for j,r,b in it.product(range(1,e),range(m+1),range(3)):
        theta=F(j,e)
        n=ceil(F(m-r,p))
        scores=[]
        if r:scores.append(H(p,r)-theta*(r-1-b)-2*j+2-b)
        if n:scores.append(H(p,n)-theta*(r-b))
        record=(2*delta(p,e,c,w,j)+max(scores),j,r,b)
        if best is None or record<best:best=record
    return best


def nodes(p,m,r):
    s=[]
    def visit(a,inf,mod,n):
        if n==1:s.append((1,a) if inf else (a,1))
        elif n:
            for j,c in enumerate(split(n,p)):
                visit(a+j*mod,inf,mod*p,c)
    visit(0,False,p,r)
    for i,c in enumerate(split(m-r,p)):
        visit(i+1 if i+1<p else 0,i+1==p,p,c)
    return s


def inv_matrix(A):
    n=len(A)
    M=[[F(v) for v in x]+[F(i==j) for j in range(n)] for i,x in enumerate(A)]
    for i in range(n):
        k=next(k for k in range(i,n) if M[k][i])
        M[i],M[k]=M[k],M[i]
        v=M[i][i];M[i]=[x/v for x in M[i]]
        for k in range(n):
            if k!=i:
                z=M[k][i];M[k]=[x-z*y for x,y in zip(M[k],M[i])]
    return [m[n:] for m in M]


def literal(p,e,c,w,f):
    val,j,r,b=opt(p,e,c,w)
    m=2*e-1
    t=add(ppow([0,1],j,f),ppow([0,1],j+1,f))
    X=list(zip(*(ppow(t,i,f) for i in range(e))))
    Xi=inv_matrix(X)
    dd=delta(p,e,c,w,j)
    aa=ppow([0,1],int(e*dd)+(j if b else 0),f)
    bb=ppow([0,1],int(e*dd)+(j if b>1 else 0),f)
    ai=ppow([0,1],-int(e*dd)-(j if b else 0),f)
    bi=ppow([0,1],-int(e*dd)-(j if b>1 else 0),f)
    aBi=rem(mul(ai,bi),f)
    import_fun=lambda x:[sum(v*z for v,z in zip(row,x)) for row in Xi]
    basis=[ppow([0,1],i,f) for i in range(e)]
    ac=[import_fun(rem(mul(aa,u),f)) for u in basis]
    bc=[import_fun(rem(mul(bb,u),f)) for u in basis]
    terms=[]
    for A,B in nodes(p,m,r):
        eval_vec=[A**i*B**(e-1-i) for i in range(e)]
        first=[sum(x*y for x,y in zip(u,eval_vec)) for u in ac]
        second=[sum(x*y for x,y in zip(u,eval_vec)) for u in bc]
        cf=hom_filter(nodes(p,m,r),nodes(p,m,r).index((A,B)),t,f)
        cf=rem(mul(cf,aBi),f)
        vfirst=min(vp(x,p) for x in first)
        vsecond=min(vp(x,p) for x in second)
        special=int(A%p==0)
        expected1=floor(valuation(aa,p,e)-dd+F((e-1)*j*special,e))
        expected2=floor(valuation(bb,p,e)-dd+F((e-1)*j*special,e))
        assert (vfirst,vsecond)==(expected1,expected2),(e,j,r,b,(vfirst,vsecond),(expected1,expected2))
        terms.append((first,second,cf,vfirst+vsecond+valuation(cf,p,e)))
    assert min(a[3] for a in terms)==-val
    for i,jj in it.product(range(e),repeat=2):
        c0=[sum(A[i]*B[jj]*C[z] for A,B,C,_ in terms) for z in range(e)]
        assert c0==ppow([0,1],i+jj,f)
    return {'p':p,'e':e,'raw':str(val),'depth':max(0,ceil(val)),
            'selected_j':j,'zero_count':r,'large_residues':b,'checks':e**2}


def main():
    idx=0;lt=[]
    for p,k in [(3,2),(3,3),(5,1),(5,2),(7,1),(7,2),(11,1)]:
        c,w=(p-1)//2,p**(k-1)
        e=c*w
        f=top(p,k)
        N=e*e//2+3
        pi=[0,1]+[0]*(e-2) if c==1 else tame_pi(p,k,f,N)
        idx+=check_indices(p,c,w,f,pi,N)
        if c==1 or e<=5:
            lt.append(literal(p,e,c,w,f))
    for p,e in [(5,4),(7,6),(11,10)]:
        f=[-p]+[0]*(e-1)+[1]
        idx+=check_indices(p,e,1,f,[0,1]+[0]*(e-2),e*e//2+3)
        lt.append(literal(p,e,e,1,f))
    assert next(x for x in lt if x['p']==7 and x['e']==3)['depth']==0
    assert all(max(0,ceil(F(2*(h-1),3)+opt(7,3,3,1)[0]))==ceil(F(2*(h-1),3)) for h in range(1,151))
    print(json.dumps({'status':'PASS','different_profiles':idx,'literal_tapes':lt},indent=2))

if __name__=='__main__':main()
