from fractions import Fraction
from itertools import combinations_with_replacement as cwr, product
from json import dumps, load
from math import gcd, lcm
from functools import reduce

n = 6
mon = {d:list(cwr(range(n),d)) for d in range(6)}
ix = {d:{m:i for i,m in enumerate(mon[d])} for d in mon}
def plus(a,b):
    return tuple(sorted(a+b))
def remove(m,j):
    i = m.index(j)
    return m[:i]+m[i+1:]
def data(name):
    with open(name+'.json') as f:
        return load(f)
def trans(M):
    return [list(row) for row in zip(*M)]

class Rational:
    add = staticmethod(lambda a,b:a+b)
    mul = staticmethod(lambda a,b:a*b)
    neg = staticmethod(lambda a:-a)
    inv = staticmethod(lambda a:Fraction(1,a))
    base = staticmethod(int)

class Quadratic:
    def __init__(self,p):
        self.p = p
        elems = range(p*p)
        def add(a,b):
            return (a+b)%p+p*((a//p+b//p)%p)
        def mul(a,b):
            x,y,z,w=a%p,a//p,b%p,b//p
            return ((x*z+(-1)*y*w)%p
                    +p*((x*w+y*z+(p==2)*y*w)%p))
        aa=[[add(a,b) for b in elems] for a in elems]
        mm=[[mul(a,b) for b in elems] for a in elems]
        ii=[0]+[r.index(1) for r in mm[1:]]
        nn=[r.index(0) for r in aa]
        self.add=lambda a,b:aa[a][b]
        self.mul=lambda a,b:mm[a][b]
        self.inv=lambda a:ii[a]
        self.neg=lambda a:nn[a]
        self.base=lambda a:a%p

def sm(K, vals):
    return reduce(K.add,vals,0)
def pr(K, vals):
    return reduce(K.mul,vals,1)
def rref(K,M):
    a=[r[:] for r in M]
    pv=[]
    for i in range(len(a[0])):
        j=len(pv)
        k=next((k for k in range(j,len(a)) if a[k][i]),None)
        if k is None:continue
        a[j],a[k]=a[k],a[j]
        p=K.inv(a[j][i])
        a[j]=[K.mul(x,p) for x in a[j]]
        for s in range(len(a)):
            if s==j or not a[s][i]:continue
            c=K.neg(a[s][i])
            a[s]=[K.add(x,K.mul(c,y)) for x,y in zip(a[s],a[j])]
        pv.append(i)
        if len(pv)==len(a):break
    return pv,a

def invert(K,H,piv):
    a=[[r[j] for j in piv]+[int(i==j) for j in range(n)] for i,r in enumerate(H)]
    q,a=rref(K,a)
    assert q==list(range(n))
    return [r[n:] for r in a]

def det(M):
    A=[r[:] for r in M]
    den=sgn=1
    for i in range(len(A)-1):
        if not A[i][i]:
            j=next((j for j in range(i+1,len(A)) if A[j][i]),None)
            if j is None:return 0
            A[i],A[j]=A[j],A[i]
            sgn=-sgn
        p=A[i][i]
        for j in range(i+1,len(A)):
            c=A[j][i]
            for k in range(i+1,len(A)):
                q,rem=divmod(p*A[j][k]-c*A[i][k],den)
                assert rem==0
                A[j][k]=q
            A[j][i]=0
        den=p
    return sgn*A[-1][-1]

def certificate(K,d):
    p=getattr(K,'p',0)
    pts=d['points']
    g=d.get('scale',1)
    ws=[K.mul(w,K.inv(g)) for w in d['weights']]
    assert len(pts)==len(ws)==len(set(map(tuple,pts)))==15
    assert all(ws)
    def val(m,pt):return pr(K,(pt[z] for z in m))
    def moments(m):return sm(K,(K.mul(w,val(m,a)) for a,w in zip(pts,ws)))
    assert all(moments(m)==0 for z in range(3) for m in mon[z])
    F={m:moments(m) for m in mon[3]}
    if not p:
        assert all(x.denominator==1 for x in F.values())
        F={m:int(x) for m,x in F.items()}
    H=[[F[plus((i,),m)] for m in mon[2]] for i in range(n)]
    piv=rref(K,H)[0] if p else d['pivots']
    Q=invert(K,H,piv)
    W=[]
    cof=1 if p else det([[r[j] for j in piv] for r in H])
    for j,m in enumerate(mon[2]):
        if j in piv:continue
        u={m:1}
        for i,z in enumerate(piv):
            u[mon[2][z]]=K.neg(sm(K,(K.mul(Q[i][k],H[k][j]) for k in range(n))))
        if not p:
            c=lcm(*(Fraction(u0).denominator for u0 in u.values()))
            assert cof%c==0
            u={m:int(c*z) for m,z in u.items()}
        assert all(sm(K,(K.mul(z,H[i][ix[2][m]]) for m,z in u.items()))==0 for i in range(n))
        W.append(u)
    M=[]
    for u,v in cwr(W,2):
        m=[0]*126
        for i,x in u.items():
            for j,y in v.items():
                pos=ix[4][plus(i,j)]
                m[pos]=K.add(m[pos],K.mul(x,y))
        M.append(m)
    D=[[K.mul(K.base(m.count(i)),F[remove(m,i)]) if i in m else 0
        for i in range(n)] for m in mon[4]]
    T=[]
    for m in mon[5]:
        a,*others=sorted(set(m))
        first=D[ix[4][remove(m,a)]]
        for h in others:
            row=[0]*36
            row[6*a:6*a+6]=list(map(K.neg,first))
            row[6*h:6*h+6]=D[ix[4][remove(m,h)]]
            T.append(row)
    M=trans(M)
    if not p:
        cD=det([D[i] for i in d['translations']])
        c4=det([M[i] for i in d['minor4']])
        c5=det([T[i] for i in d['minor5']])
        assert cD and c4 and c5 and cof
        bad=abs(g*cD*c4*c5*cof)
    else:
        cD=len(rref(K,D)[0])
        c4=len(rref(K,[M[i] for i in d['rank4_rows']])[0])
        c5=len(rref(K,[T[i] for i in d['rank5_rows']])[0])
        assert (cD,c4,c5)==(6,120,36)
        bad=0
    B=[{():1}]+[{(i,):1} for i in range(n)]
    B += [{mon[2][l]:Q[j][i] for j,l in enumerate(piv)} for i in range(n)]
    m=next(m for m in mon[3] if F[m])
    B.append({m:K.inv(F[m])})
    ds=[0]+[1]*6+[2]*6+[3]
    V=[[sm(K,(K.mul(s,val(m,pt)) for m,s in u.items())) for pt in pts] for u in B]
    for i,j,k in product(range(14),repeat=3):
        deg=ds[i]+ds[j]+ds[k]
        if deg>3:continue
        got=sm(K,(pr(K,a) for a in zip(ws,V[i],V[j],V[k])))
        want=0
        if deg==3:
            q=sorted((i,j,k))
            if q==[0,0,13]:want=1
            elif q[0]==0 and 1<=q[1]<=6 and 7<=q[2]<=12:want=int(q[2]-q[1]==6)
            elif 1<=q[0] and q[2]<=6:want=F[tuple(v-1 for v in q)]
        assert got==want
    return bad, dict(field_order=p*p or 'Q', points=15,
        contraction=cof, translation_minor=cD, quartic_minor=c4,
        quintic_minor=c5, exact_ordered_coefficients=14**3,
        low_moment_constraints=28)

from itertools import product,combinations_with_replacement as cwr
from math import gcd,prod
from random import Random
I=mon; sq=Rational; rr=rref; inverse=invert
def Der(K,d):
    w=[K.mul(x,K.inv(d.get('scale',1))) for x in d['weights']]
    F={t:sm(K,(K.mul(y,pr(K,(a[i] for i in t))) for y,a in zip(w,d['points']))) for t in I[3]}
    HH=[[F[plus((i,),t)] for t in I[2]] for i in range(6)]
    M=[]
    for t in I[3]:
        r=[0]*37
        for j,b in enumerate(t):
            for a in range(6):
                u=6*b+a
                r[u]=K.add(r[u],F[tuple(sorted(t[:j]+(a,)+t[j+1:]))])
        r[-1]=K.neg(F[t]);M.append(r[1:])
    piv=rr(K,HH)[0] if getattr(K,'p',0) else d['pivots']
    Q=inverse(K,HH,piv)
    Dr=[]
    for j,u in enumerate(I[2]):
        if j in piv:continue
        row=[K.neg(sm(K,(K.mul(Q[i][k],HH[k][j]) for k in range(6)))) for i in range(6)]
        t={u:1};t.update({I[2][l]:r for l,r in zip(piv,row)})
        if not getattr(K,'p',0):
            D=det([[r[i] for i in piv] for r in HH])
            t={k:int(D*v) for k,v in t.items()}
        for z in range(6):
            rr0=[0]*6
            for (a,b),v in t.items():
                if a==z:rr0[b]=K.add(rr0[b],v)
                if b==z:rr0[a]=K.add(rr0[a],v)
            Dr.append(rr0)
    return M,Dr

def find(A,seed):
    js=list(range(len(A)));Random(seed).shuffle(js)
    n=len(A[0])
    piv={}
    selected=[]
    for i in js:
        row={j:int(x)%101 for j,x in enumerate(A[i]) if int(x)%101}
        while row:
            j=min(row);b=row[j]
            if j not in piv:
                inv=pow(b,-1,101);piv[j]={k:v*inv%101 for k,v in row.items()}
                selected.append(i)
                break
            for k,v in piv[j].items():
                s=(row.get(k,0)-b*v)%101
                if s:row[k]=s
                else:row.pop(k,None)
        if len(piv)==n:return det([A[i] for i in selected]), selected
    return 0, []
def strip(v,base):
    v=abs(v)
    while True:
        g=gcd(v,abs(base))
        if g<=1:return v
        v//=g
out={'witnesses': [certificate(Rational(), d)[1] for d in data('odd-menu')]}
orig=[];new=[]; table=[]
for i,d in enumerate(data('odd-menu')):
    M,Dr=Der(sq(),d)
    M=[[int(a) for a in row] for row in M]
    Dr=[[int(a) for a in row] for row in Dr]
    orig.append(prod(abs(out['witnesses'][i][k]) for k in
                    ('contraction','translation_minor','quartic_minor','quintic_minor'))*d['scale'])
    vals=[]
    for A in (M,Dr):
        z=0;inds=[]
        for j in range(16):
            val,selected=find(A,j)
            if val:
                vz=strip(val,orig[-1])
                z=gcd(z,vz);inds.append({"determinant":val,"rows":selected,"stripped":vz})
                if z==1:break
        assert z==1
        vals.append((z,inds))
    new.append(vals)
    table.append(vals)
B=gcd(*(a*x[0][0]*x[1][0] for a,x in zip(orig,new)))
assert B//(B&-B)==3**93
print(dumps({"additional_integer_certificates":table,"common_bad_odd_part":B//(B&-B)},sort_keys=True,indent=2))
