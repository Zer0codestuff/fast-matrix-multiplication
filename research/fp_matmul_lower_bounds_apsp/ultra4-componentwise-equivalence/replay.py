"""Finite exact replay for the componentwise/max-plus reductions (standard library)."""
import functools, itertools, json, random, sys
from fractions import Fraction as Qf
from decimal import Decimal, localcontext
from pathlib import Path
P=Path(__file__).resolve().parent
BITS=78
SCALE=1<<BITS

def ceil(a,b):
    return -((-a)//b)

def near(a,b):
    n,r=divmod(a,b)
    return n + (2*r>b or 2*r==b and n%2==1)

def log_floor(a,b):
    assert a>0 and b>0
    d=a.bit_length()-b.bit_length()
    if (a<b<<d if d>=0 else a<<-d<b):d-=1
    return d

def fraction_tick(a,b):
    return a*SCALE//b,ceil(a*SCALE,b)

def ln_core(a,b):
    # Rational input 1 <= a/b <= 2; fixed-point interval for 2 atanh(z).
    assert b<=a<=2*b
    lo,hi=fraction_tick(a-b,a+b)
    sl,sh=lo*lo//SCALE,ceil(hi*hi,SCALE)
    T0=T1=0
    # z<=1/3, tail after this many terms is strictly under one tick.
    r=BITS//3+6
    for j in range(r):
        T0+=2*lo//(2*j+1)
        T1+=ceil(2*hi,2*j+1)
        lo=lo*sl//SCALE
        hi=ceil(hi*sh,SCALE)
    return T0,T1+1

LN2=ln_core(2,1)

def ln_interval(a,b):
    k=log_floor(a,b)
    if k>=0:b<<=k
    else:a<<=-k
    t,u=ln_core(a,b)
    return t+min(k*LN2[0],k*LN2[1]),u+max(k*LN2[0],k*LN2[1])

def div_ln2(lo,hi):
    R=[Qf(a,b) for a,b in itertools.product((lo,hi),LN2)]
    return min(R),max(R)

def log2_bounds(a,b):
    return div_ln2(*ln_interval(a,b))

def grid_interval(v,Q):
    lo,hi=v
    s=(lo+hi)*Q/2
    z=near(s.numerator,s.denominator)
    assert max(abs(Qf(z,Q)-lo),abs(Qf(z,Q)-hi))<=Qf(1,Q)
    return z

@functools.lru_cache(None)
def log2_grid(a,b,Q):
    return grid_interval(log2_bounds(a,b),Q)

@functools.lru_cache(None)
def gumbel_grid(j,B,Q):
    a,b=2*j+1,2**(B+1)
    lo,hi=ln_interval(a,b)
    assert lo<=hi<0
    p=log2_bounds(-hi,SCALE)[0]
    q=log2_bounds(-lo,SCALE)[1]
    return grid_interval((-q,-p),Q)

def g_center(Q):
    p=log2_bounds(LN2[0],SCALE)[0]
    q=log2_bounds(LN2[1],SCALE)[1]
    return grid_interval((-q,-p),Q)

def exp_bound(lo,hi):
    # exp(x) on 0 <= x <= 1, all positive terms.
    assert 0<=lo<=hi<=SCALE
    a=b=t=u=SCALE
    for j in range(1,BITS+4):
        t=t*lo//(SCALE*j);u=ceil(u*hi,SCALE*j)
        a+=t;b+=u
    return a,b+1

def from_grid(z,Q,prec):
    e,f=divmod(z,Q)
    lo,hi=exp_bound(f*LN2[0]//Q,ceil(f*LN2[1],Q))
    c=near((lo+hi)*(1<<(prec-1)),2*SCALE)
    # This certifies the actual stored significand, including exponent carry.
    assert max(abs(Qf(c,1<<(prec-1))-Qf(x,SCALE)) for x in (lo,hi))<=Qf(1,1<<(prec-1))
    return c,e-(prec-1)

def p2(e):
    return Qf(2**e) if e>=0 else Qf(1,2**(-e))

def round_scaled(q,e,prec):
    if not q:return 0,0
    sg=1 if q>0 else -1
    q=abs(q)
    k=log_floor(q.numerator,q.denominator)-(prec-1)
    r=q*p2(-k)
    return sg*near(r.numerator,r.denominator),e+k

def point(z):
    a,e=z
    return e+abs(a).bit_length()-1 if a else None

def grid_input(z,Q):
    a,e=z
    if not a:return None
    h=abs(a).bit_length()-1
    return Q*(e+h)+log2_grid(abs(a),1<<h,Q)

def compact_sum(terms,prec,cut=26):
    E=max((point(u)for u in terms if u[0]),default=None)
    if E is None:return (0,0)
    return round_scaled(sum((a*p2(e-E)for a,e in terms if a and point((a,e))>=E-cut),Qf(0)),E,prec)

def run_plus(A,B):
    m,n,p=len(A),len(B),len(B[0])
    Y=[[None]*p for _ in range(m)]
    for i,k in itertools.product(range(m),range(p)):
        Y[i][k]=max((A[i][j]+B[j][k]for j in range(n)if A[i][j]is not None and B[j][k]is not None),default=None)
    return Y

def recover_signed(A,B,T,Q,Bbits,seed,prec):
    m,n,p=len(A),len(B),len(B[0])
    rr=random.Random(seed)
    U=[[grid_input(x,Q) if ((x[0]>0)if side==0 else (x[0]<0))else None for x in a]
       for side in range(2) for a in A]
    V=[[grid_input(x,Q) if ((x[0]>0)if side==0 else (x[0]<0))else None
         for side in range(2)for x in b]for b in B]
    O=[[[]for k in range(2*p)]for i in range(2*m)]
    for _ in range(T):
        g=[gumbel_grid(rr.getrandbits(Bbits),Bbits,Q)for j in range(n)]
        Z=run_plus(U,[[x+r if x is not None else None for x in b]for b,r in zip(V,g)])
        for i,k in itertools.product(range(2*m),range(2*p)):
            if Z[i][k]is not None:O[i][k].append(Z[i][k])
    g0=g_center(Q)
    H=[]
    for i,k in itertools.product(range(2*m),range(2*p)):
        l=O[i][k]
        assert len(l) in (0,T)
        H.append(from_grid(sorted(l)[T//2]-g0,Q,prec)if l else (0,0))
    def take(i,k):
        a,b,c,d=(H[x*(2*p)+y] for x,y in ((i,k),(i+m,k),(i,k+p),(i+m,k+p)))
        return compact_sum((a,(-b[0],b[1]),(-c[0],c[1]),d),prec)
    return [[take(i,k)for k in range(p)]for i in range(m)]

def err_certificate(A,B,C):
    m,n,p=len(A),len(B),len(B[0]); rs=[];zero=0
    for i,k in itertools.product(range(m),range(p)):
        prod=[(A[i][j][0]*B[j][k][0],A[i][j][1]+B[j][k][1])for j in range(n)]
        E=max((point(u)for u in prod if u[0]),default=None)
        a,e=C[i][k]
        if E is None:
            assert not a;zero+=1;continue
        L=[b*p2(f-E)for b,f in prod if b and point((b,f))>=E-91]
        D=sum(1 for b,f in prod if b and point((b,f))<E-91)*p2(-91)
        S=sum(map(abs,L));R=sum(L)
        if not a:ap=0;delta=0
        elif point((a,e))<E-91:ap=0;delta=p2(-91)
        else:
            assert point((a,e))<=E+(n.bit_length()+1)
            ap=a*p2(e-E);delta=0
        rs.append((abs(ap-R)+delta+D)/S)
    return max(rs,default=Qf(0)),zero

def exact_lower():
    weights=[None,-4,-1,0,3,7]
    n=3;K=(3*n).bit_length();cases=0;zero=0
    for x,y in itertools.product(itertools.product(weights,repeat=n),repeat=2):
        v=[a+b for a,b in zip(x,y)if a is not None and b is not None]
        if not v:zero+=1;continue
        m=max(v);s=sum(p2(K*(a-m))for a in v)
        for t in (s/2,s*Qf(3,2)):
            q=log_floor((2*t).numerator,(2*t).denominator)
            assert (K*m+q)//K==m
        cases+=1
    huge=10**100+327
    extreme=0
    # True compressed sums for cases that include one astronomical gap.
    # Enclose the dropped terms without ever materializing the huge power.
    for sign,offset in itertools.product((-1,1),range(251)):
        m=sign*huge+offset
        gap=huge+offset
        assert K*gap>80
        r=Qf(1)+p2(-K*K)
        for t in (r/2,(r+p2(-80))*Qf(3,2)):
            c=log_floor((2*t).numerator,(2*t).denominator)
            assert (K*m+c)//K==m
        extreme+=1
    return cases,zero,extreme

def fixtures():
    H=10**48+31
    rr=random.Random(8269237)
    for mode in ('balanced signed', 'large gaps', 'dense tied magnitudes'):
        m,n,p=(5,7,6) if mode=='balanced signed' else (4,8,7) if mode=='large gaps' else (4,9,5)
        U=[(-1)**i*(i+1)*H for i in range(m)]
        V=[(-1)**k*(k+3)*H for k in range(p)]
        J=[(-1)**j*(j+5)*H for j in range(n)]
        A=[];B=[]
        for i in range(m):
            A.append([])
            for j in range(n):
                e=U[i]+J[j]
                q=rr.randint(1024,2047)*rr.choice((-1,1))
                if mode=='large gaps':e+=rr.randrange(-2,3)*H+rr.randrange(-25,25)
                elif mode=='dense tied magnitudes':q=1024
                if mode=='balanced signed'and (i==m-1 or (i+j)%8==0):q=0
                A[-1].append((q,e-10))
        for j in range(n):
            B.append([])
            for k in range(p):
                e=V[k]-J[j]
                q=rr.randint(1024,2047)*rr.choice((-1,1))
                if mode=='large gaps':e+=rr.randrange(-2,3)*H+rr.randrange(-25,25)
                elif mode=='dense tied magnitudes':q=1024
                if mode=='balanced signed'and (k==p-1 or (j+k)%8==0):q=0
                B[-1].append((q,e-10))
        yield mode,A,B

def independently_verify_grids(Q,B):
    rr=random.Random(237987)
    with localcontext() as d:
        d.prec=95
        two=Decimal(2);h=two.ln()
        J=[0,1,(1<<B)-1,(1<<B)-2]+[rr.randrange(1<<B)for _ in range(128)]
        for j in J:
            u=Decimal(2*j+1)/Decimal(1<<(B+1))
            p=-( -u.ln()).ln()/h
            assert abs(Decimal(gumbel_grid(j,B,Q))/Decimal(Q)-p)<Decimal(1)/Decimal(Q)
        for i in [-Q*8,-Q,-1,0,1,Q+1]+[rr.randrange(-9*Q,9*Q)for _ in range(128)]:
            v,e=from_grid(i,Q,21)
            target=(Decimal(i)/Decimal(Q)*h).exp()
            assert abs(Decimal(v)*two**e-target)<=target*two**(-20)
    return len(J)+134

def verify_diagonal_limits():
    for ell in range(1,97):
        z=p2(-ell)
        A=[[1,z],[z,1]]
        B=[[z,1],[1,z]]
        D=[[sum(A[i][j]*B[j][k]for j in range(2))for k in range(2)]for i in range(2)]
        weights=[[max(Qf(A[i][j]*B[l][k],D[i][k])for i,k in itertools.product(range(2),repeat=2))
                  for j in range(2)]for l in range(2)]
        optimum=p2(ell-1)
        # Exact two-cycle lower bound, attained by equal scales.
        assert weights[0][1]*weights[1][0]==optimum**2
        assert max(map(max,weights))==optimum
    return 96

def main():
    report={}
    report['lower_reduction_exhaustive']=list(exact_lower())
    report['diagonal_loss_exact_fixtures']=verify_diagonal_limits()
    Q=2048;B=14;prec=21;T=4097
    report['independent_transcendental_probes']=independently_verify_grids(Q,B)
    for r,(nam,A,Z) in enumerate(fixtures()):
        res=recover_signed(A,Z,T,Q,B,89483+r,prec)
        error,zero=err_certificate(A,Z,res)
        assert error<Qf(1,16),str(error)
        report[nam]={'dims':[len(A),len(Z),len(Z[0])],'draws':T,
                     'grid':Q,'noise_bits':B,'precision':prec,
                     'verified_max_error':[error.numerator,error.denominator],
                     'structural_zeros':zero,
                     'output':[[[a,e]for a,e in row]for row in res]}
        print(nam,'max certified |A||B|-scaled error',float(error),'exact support zeros',zero,flush=True)
    print('Lower checked positive/zero/extreme-exponent cases:',report['lower_reduction_exhaustive'])
    print('Independent transcendental probes:',report['independent_transcendental_probes'])
    f=P/'checks.json'
    if '--verify' in sys.argv:assert json.loads(f.read_text())==report
    else:f.write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
