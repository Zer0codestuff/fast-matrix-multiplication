"""Small full-coefficient certificate for the simultaneous-coprime interpolation patch."""
import itertools,math,json
from fractions import Fraction as F
from pathlib import Path

def crt(vals,moduli):
    D=math.prod(moduli)
    return sum(a*(D//p)*pow(D//p,-1,p) for a,p in zip(vals,moduli,strict=True))%D
def rem(A,B,p):
    A=list(A);B=list(B)
    for i in range(len(A)-1,len(B)-2,-1):
        for j,a in enumerate(B):A[i-len(B)+1+j]=(A[i-len(B)+1+j]-a*A[i])%p if j<len(B)-1 else 0
    return tuple(A[:len(B)-1])
def monic_irred(p,s):
    for A in itertools.product(range(p),repeat=s):
        A=A+(1,)
        if all(any(rem(A,B+(1,),p)) for d in range(1,s//2+1) for B in itertools.product(range(p),repeat=d)):
            return A
    raise AssertionError('no irreducible polynomial')
def mull(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):C[i+j]+=a*b
    return C
def adj_e(A,B,s):
    A=[list(map(F,a))+[F(b)] for a,b in zip(A,B,strict=True)]
    q=F(1)
    for i in range(s):
        j=next(j for j in range(i,s) if A[j][i])
        if i!=j:q=-q;A[i],A[j]=A[j],A[i]
        t=A[i][i];q*=t;A[i]=[x/t for x in A[i]]
        for k in range(s):
            if k!=i:
                r=A[k][i];A[k]=[x-r*y for x,y in zip(A[k],A[i],strict=True)]
    assert q.denominator==1 and all((a[-1]*q).denominator==1 for a in A)
    return int(q),[int(a[-1]*q) for a in A]
def coeffint(a,b):
    M=a+b-1; s=max(1,(M-1).bit_length())
    ps=[j for j in range(2,M) if all(j%h for h in range(2,math.isqrt(j)+1))]
    chosen=[monic_irred(p,s) for p in ps]
    P=[crt(cs,ps) for cs in zip(*chosen,strict=True)];P[-1]=1
    def add(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
    def sc(a,k):return tuple(k*x for x in a)
    def mul(a,b):
        C=mull(a,b)
        for k in reversed(range(s,len(C))):
            q=C[k]
            for j in range(s):C[k-s+j]-=P[j]*q
        return tuple(C[:s])
    def sub(a,b):return add(a,sc(b,-1))
    unit=(1,)+(0,)*(s-1);zero=(0,)*s
    def decode(N):
        # Linear maps from evaluations to coefficient vectors, scaled by a common denominator D.
        D=[];rows=[]
        for i,u in enumerate(N):
            v=unit;A=[unit]
            for j,t in enumerate(N):
                if i==j:continue
                v=mul(v,sub(u,t))
                B=[zero]*(len(A)+1)
                for k,x in enumerate(A):
                    B[k]=sub(B[k],mul(t,x));B[k+1]=add(B[k+1],x)
                A=B
            basis=[mul(v,[int(i==j) for j in range(s)]) for i in range(s)]
            n,w=adj_e(list(zip(*basis,strict=True)),unit,s)
            assert mul(v,w)==sc(unit,n)
            D.append(n);rows.append([mul(w,a) for a in A])
        Δ=math.prod(D);rows=[[sc(z,Δ//q) for z in ro] for q,ro in zip(D,rows,strict=True)]
        for d in range(M):
            vals=[]
            for x in N:
                u=unit
                for _ in range(d):u=mul(u,x)
                vals.append(u)
            for e in range(M):
                y=zero
                for ro,z in zip(rows,vals,strict=True):y=add(y,mul(ro[e],z))
                assert y==sc(unit,Δ*int(d==e))
        return Δ
    nodes1=[sc(unit,i) for i in range(M)]
    nodes2=[tuple(crt([(i//p**k)%p for p in ps],ps) for k in range(s)) for i in range(M)]
    assert all(len({tuple(z%p for z in t) for t in nodes2})==M for p in ps)
    D1=decode(nodes1);D2=decode(nodes2)
    assert math.gcd(D1,D2)==1
    U=pow(D1,-1,abs(D2));V=(1-U*D1)//D2
    assert U*D1+V*D2==1
    return dict(convolution_lengths=[a,b],M=M,prime_fields=ps,extension_degree=s,polynomial=P,
                D1=D1,D2=D2,bezout=[U,V],monomial_evaluation_replay=2*M*M,
                integral_bilinear_rank_upper=(1+s*s)*M)
Z=[coeffint(a,b) for a,b in [(3,3),(4,4),(5,5)]]
with Path('audit_crt_patch_result.json').open('x') as q:json.dump(Z,q,indent=2);q.write('\n')
print(json.dumps([{k:q[k] for k in ('M','extension_degree','prime_fields','monomial_evaluation_replay')} for q in Z]))
