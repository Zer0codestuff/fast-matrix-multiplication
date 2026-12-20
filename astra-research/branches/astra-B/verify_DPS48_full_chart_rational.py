"""Padé recover full-chart jets and verify 4096 rational function identities."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from flint import fmpq_poly,nmod_mat,fmpq
import sys,time,json
from reconstruct_DPS48_full_tangent import frac,get_data

def pade(S,a,b,p):
    rows=[[S[i-j]%p if i-j>=0 else 0 for j in range(1,b+1)]+[(-S[i])%p]for i in range(a+1,len(S))]
    if b:
        R,k=nmod_mat(rows,p).rref();H=[next(i for i in range(b+1)if R[j,i])for j in range(k)]
        if b in H:return None
        Q=[1]+[0]*b
        for i,j in enumerate(H):Q[j+1]=int(R[i,b])
    else:
        if any(z for v in rows for z in v):return None
        Q=[1]
    P=[sum(Q[j]*S[i-j]for j in range(min(i,b)+1))%p for i in range(a+1)]
    if not all(sum(Q[j]*S[i-j]for j in range(min(i,b)+1))%p==(P[i]if i<=a else 0)for i in range(len(S))):return None
    return P+Q
def join(X,pr):
    R=X[0][:];m=pr[0]
    for S,p in zip(X[1:],pr[1:],strict=True):
        c=pow(m,-1,p)
        R=[x+m*((y-x)*c%p)for x,y in zip(R,S,strict=True)];m*=p
    return tuple(frac(x,m)for x in R)

def fits(S,P):
    n=min(map(len,S));L=[(a,b)for a in range(min(7,n-2))for b in range(min(7,n-2))if a+b<=n-3]
    L.sort(key=lambda q:(sum(q),max(q),q))
    for a,b in L:
        T=[pade(U[:n],a,b,p)for U,p in zip(S,P,strict=True)]
        if not all(D is not None for D in T):continue
        try:R=join(T,P)
        except ArithmeticError:continue
        return R[:a+1],R[a+1:]
    return None

def fg(v):return fmpq_poly([fmpq(x.numerator,x.denominator)for x in v])
def qp(p,q):
    d,m=divmod(p,q);assert not m
    return d
def lcmq(a,b):
    if not a:return b
    c=qp(a,a.gcd(b))*b
    return c/c.leading_coefficient()
def verify(P,scale):
    V=[];D=[]
    for r in range(48):
        X=[];M=fmpq_poly([1])
        for a in range(3):
            T=[P[(a*48+r)*16+i]for i in range(16)]
            q=fmpq_poly([1])
            for w,v in T:q=lcmq(q,v)
            X.append([(i,w*qp(q,v))for i,(w,v)in enumerate(T)if w]);M*=q
        V.append(X);D.append(M)
    H=fmpq_poly([1])
    for q in D:H=lcmq(H,q)
    C=[fmpq_poly([])for _ in range(4096)]
    for U,q in zip(V,D,strict=True):
        z=qp(H,q)
        P=tuple(([(i,w*z)for i,w in U[0]],*U[1:]))
        for (i,u),(j,v),(k,w)in product(*P):C[(i*16+j)*16+k]+=u*v*w
    L={(4*i+j,4*j+k,4*i+k)for i,j,k in product(range(4),repeat=3)}
    no=[];H=H*scale**3
    for i,j,k in product(range(16),repeat=3):
        q=C[(i*16+j)*16+k]
        if q!=(H if (i,j,k)in L else 0):no.append((i,j,k))
    return H.degree(),no

def run(name,deg,mode='axes'):
    name0=name+('-custom'if mode=='custom'else '')
    D=Path('.');A=[json.loads(P.read_bytes())for P in sorted(D.glob(f'DPS48-FULL-CHART-FORMAL-{name0}-p*-order{deg}-count*.json'))]
    pr=[B['prime']for B in A];assert len(pr)>=2
    O=[];F0,s=get_data(name);t0=time.monotonic()
    for i in range(max(len(B['axes'])for B in A)):
        if any(len(B['axes'])<=i for B in A):continue
        G=[B['axes'][i]for B in A];assert len({B['orders']for B in G})==1
        g=G[0]['orders']
        if g<4:continue
        U=[]
        for B in G:
            S=[[0]*2304 for _ in range(g+1)]
            for j,R in enumerate(B['series']):
                for i0,x in R:S[j][i0]=x
            U.append(tuple(zip(*S,strict=True)))
        R=[]
        for j in range(2304):R.append(fits([V[j]for V in U],pr))
        n=sum(X is not None for X in R)
        J=dict(axis=i,formal_order=g,fit_count=n,primes=pr,tangent_coords=G[0].get('tangent_coords'))
        if n==2304:
            K=[(fg(u),fg(v))for u,v in R]
            assert all(a[0]/b[0]==F0[k//768][k//16%48][k%16]for k,(a,b)in enumerate(K))
            q,E=verify(K,s);J.update(polynomial_denominator_degree=q,exact_bad_entries=len(E),first_errors=E[:10])
            if not E:J['rational_curve']=[(list(map(str,a)),list(map(str,b)))for a,b in R]
        O.append(J)
        Path(f'DPS48-FULL-CHART-RATIONAL-{name0}-order{deg}.json').write_text(json.dumps(O,indent=2)+'\n')
        print({k:v if k!='rational_curve'else len(v)for k,v in J.items()},time.monotonic()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),sys.argv[3]if len(sys.argv)>3 else 'axes')
