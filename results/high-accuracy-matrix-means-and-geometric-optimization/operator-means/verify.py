import json
from fractions import Fraction as F
from math import isqrt
P=88; eps=F(1,2**45)
def p2(e): return F(2**e) if e>=0 else F(1,2**(-e))
def fl2(x):
    assert x>0
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<p2(e): e-=1
    assert p2(e)<=x<2*p2(e)
    return e
def rnd(x,p=P):
    z=x*p2(p); a=z.numerator//z.denominator
    return F(a+(2*(z-a)>1 or (2*(z-a)==1 and a%2)),2**p)
def root(x,p=P,rel=False):
    if not x:return F(0)
    sh=p-fl2(x)//2 if rel else p
    y=x*p2(2*sh)
    return isqrt(y.numerator//y.denominator)*p2(-sh)
def T(A):return [list(a) for a in zip(*A)]
def mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in T(B)]for a in A]
def diag(d):return [[x if i==j else F(0) for j in range(len(d))]for i,x in enumerate(d)]
def plus(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def scale(A,b):return [[x*b for x in a]for a in A]
def neg(A):return scale(A,F(-1))
def sub(A,B):return plus(A,neg(B))
def inv(A):
    a,b=A[0];c,d=A[1];t=a*d-b*c
    assert t
    return [[d/t,-b/t],[-c/t,a/t]]
def cong(X,A):return mm(mm(X,A),T(X))
def rd(A):return [[rnd(x)for x in a]for a in A]
def psd(A):
    if len(A)==1:return A[0][0]>=0
    a,b=A[0];c,d=A[1]
    assert b==c
    return min(a,d)>=0 and a*d>=b*c
def lo(A,B,e=eps):
    assert psd(sub(A,scale(B,1-e))) and psd(sub(scale(B,1+e),A))
def bounded(A,K):
    n=len(A)
    assert psd(sub(A,diag([1/F(K)]*n))) and psd(sub(diag([F(K)]*n),A))
def mean_func(tag,x):
    if tag=='arith':return (1+x)/2
    if tag=='harm':return 2*x/(1+x)
    if tag=='left':return F(1)
    if tag=='right':return x
    if tag=='geom':
        r=F(isqrt(x.numerator),isqrt(x.denominator)); assert r*r==x;return r
    if tag=='heinz':return (1+mean_func('geom',x)+x)/3
    raise AssertionError(tag)
def physical(d,C):return cong(diag(d),C)
def conorm(A,d):return physical([1/x for x in d],A)
def chart(d,sigma,J,O,m):
    # F=Q^T D R=Sigma; L*=U*=I; common O and repeated nearby m.
    Q=T(inv(J)); R=mm(mm(diag([1/x for x in d]),J),diag(sigma))
    C=mm(R,T(R)); A=mm(J,T(J))
    assert mm(mm(T(Q),diag(d)),R)==diag(sigma)
    bounded(C,16);bounded(A,16)
    L0=O; U0=O; J0=mm(J,O)
    jminus=mm(R,U0)
    Jshort=rd(mm(J,rd(L0))); Jmshort=rd(mm(R,rd(U0)))
    # Literal identity uses exact D^-1 J0 M; approximation uses R U0.
    Jmexact=mm(mm(diag([1/x for x in d]),J0),diag(m))
    assert mm(mm(J0,diag([v*v for v in m])),T(J0))==cong(J,diag([v*v for v in m]))
    al=0; ah=0; counts=0; checks=0
    for tag in ('arith','harm','geom','left','right','heinz'):
        fu=[mean_func(tag,x*x) for x in d]
        fv=[mean_func(tag,x*x) for x in m]
        Y=[]
        for i in range(2):
            row=[]
            for j in range(2):
                u=d[i]**2;v=m[j]**2
                if v<=u:
                    w=fv[j]/fu[i]; p=Jshort[i][j];al+=1
                else:
                    w=u*fv[j]/(v*fu[i]);p=Jmshort[i][j];ah+=1
                    # Exact branch identity squared, also signs in fixture.
                    assert Jmexact[i][j]**2*w==J0[i][j]**2*fv[j]/fu[i]
                assert 0<w<=1
                row.append(rnd(p*root(w)))
            Y.append(row)
        core=mm(Y,T(Y))
        bounded(core,32)
        # Input physical mass grade independent of B ratio.
        mass=[p2(-283),p2(241)]
        grade=[root(mass[i]**2*fu[i],rel=True) for i in range(2)]
        exact=physical(mass,cong(J,diag([mean_func(tag,v*v)for v in sigma])))
        actual=physical(grade,core);lo(actual,exact)
        checks+=1
        for i in range(2):
            g=mass[i]**2*fu[i]
            assert (1-eps)*g<=grade[i]**2<=(1+eps)*g
            counts+=1
    return al,ah,checks,counts
I=diag([F(1),F(1)])
O=[[F(3,5),F(-4,5)],[F(4,5),F(3,5)]]
al=ah=checks=grades=0
for mag in (0,1,16,128,512):
    for common in (-350,0,290):
        d=[p2(common-mag),p2(common+mag)]
        for kind in (0,1):
            # Lower triangular mass mix of constant size; other orientation tiny.
            JJ=[[F(1),F(1,4)*d[0]/d[1]],[F(1,2),F(1)]] if kind==0 else [[F(1),F(1,2)*d[0]/d[1]],[F(-1,4),F(1)]]
            for flip in (False,True):
                e=list(d); J=JJ
                if flip:
                    e=e[::-1];J=[a[::-1]for a in JJ[::-1]]
                sigma=[e[0]*2,e[1]/2]
                # test noncommon unequal spectral modes; exact dyadic factors
                a,b,c,g=chart(e,sigma,J,I,sigma);al+=a;ah+=b;checks+=c;grades+=g
        # exact/near repeated cluster: only at common d.
        e=[p2(common)]*2
        for z in (F(0),p2(-75)):
            sigma=[e[0],e[0]*(1+z)];m=[e[0]]*2
            J=[[F(1),F(1,8)],[F(1,2),F(1)]]
            a,b,c,g=chart(e,sigma,J,O,m);al+=a;ah+=b;checks+=c;grades+=g
# Rational noncommuting DAG, actual bounded grade arithmetic with exact independent dense references.
def coarse(A,d):
    C=rd(conorm(A,d));bounded(C,16);return (d,C)
def addrep(X,Y):
    d,a=X;e,b=Y
    h=[d[i]**2+e[i]**2 for i in range(len(d))]
    j=[root(x,rel=True)for x in h]
    r=[root(d[i]**2/h[i])for i in range(len(d))]
    t=[root(e[i]**2/h[i])for i in range(len(d))]
    return j,rd(plus(physical(r,a),physical(t,b)))
def invrep(X):
    d,a=X;j=[1/z for z in d]
    # short compact reciprocal root of exact grade inverse
    j=[root(v*v,rel=True)for v in j]
    return j,rd(inv(a))
def srep(X,c):
    d,a=X;j=[root(c*v*v,rel=True)for v in d]
    return j,a
def hrep(X,Y):return srep(invrep(addrep(invrep(X),invrep(Y))),F(2))
def arep(X,Y):return srep(addrep(X,Y),F(1,2))
def val(X):return physical(*X)
dag=0; sch=0
for k in (1,50,300):
    d=[p2(k),p2(-k)];e=d[::-1]
    X=(d,[[F(1),F(1,4)],[F(1,4),F(2)]])
    Y=(e,[[F(2),F(-1,8)],[F(-1,8),F(1)]])
    U=val(X);V=val(Y)
    for it in range(7):
        if it%3==0:
            X=arep(X,Y);U=scale(plus(U,V),F(1,2))
        elif it%3==1:
            X=hrep(X,Y);U=scale(inv(plus(inv(U),inv(V))),F(2))
        else:
            X=invrep(X);U=inv(U)
        bounded(X[1],32)
        lo(val(X),U)
        dag+=1
        dr,C=X;a,b=C[0];_,z=C[1]
        cr=rnd(z-b*b/a);out=dr[1]**2*cr
        a,b=U[0];_,z=U[1];ex=z-b*b/a
        assert (1-eps)*ex<=out<=(1+eps)*ex;sch+=1
# Exact two-matrix closure obstructions for exponents outside [0,1].
obs=0
for g in (4,16,64,256):
    x=F(1);y=p2(2*g)
    D=[F(1),p2(g)]
    for J,ff,cid in (([[F(1),F(0)],[F(1),F(1)]],lambda z:1/z,1),
                     ([[F(1),p2(-g)],[F(0),F(1)]],lambda z:z*z,0)):
        A=mm(J,T(J));B=cong(J,diag([x,y]));Cb=conorm(B,D)
        bounded(A,3);bounded(Cb,3)
        E=cong(J,diag([ff(x),ff(y)]))
        assert E[cid][cid]/ff([x,y][cid])==1+y
        obs+=1
print(json.dumps(dict(grid_bits=P,loewner_tolerance_power=-45,branch_leq=al,branch_gt=ah,paired_mean_loewner_checks=checks,compact_grade_checks=grades,dag_checks=dag,schur_checks=sch,obstruction_checks=obs),sort_keys=True,indent=2))

