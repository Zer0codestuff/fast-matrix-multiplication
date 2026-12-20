"""Exact benign matrix multiplication residual, stock S, K rank24, quotient3, eight external products."""
from pathlib import Path
import json,sys,itertools,collections
from binary425_D109_single_axis_tangent import bits,calc,target
cuts='--cuts' in sys.argv
P=Path('binary425-D392-q3-eight-seed1'+('-cuts' if cuts else ''))
SRC=json.loads(Path('binary425-D108-input-bits.json').read_text())['pool'][1]['terms']
RAW=[sum(b<<(10*i)for i in bits(a)) for a,b,w in SRC]
X=[sum(1<<(10*(2*(j%4)+k)+5*k+j//4)for k in range(2))for j in range(20)]
M=[int(s.split()[0]) for s in Path('binary425-D115-extension-seed1.txt').read_text().splitlines()[21:64]]
Q={int(s.split()[3]) for s in Path('binary425-D390-q3-eight-seed1.log').read_text().splitlines() if s.startswith('Q3_HIT ')}
assert len(Q)==1
mask=Q.pop()
def xor(xx):
    z=0
    for a in xx:z^=a
    return z
def ins(B,v):
    for k in sorted(B,reverse=True):
        if v>>k&1:v^=B[k]
    if not v:return False
    B[v.bit_length()-1]=v;return True
def rem(B,v):
    for k in sorted(B,reverse=True):
        if v>>k&1:v^=B[k]
    return v
K=[];E={};S={}
for z in RAW:assert ins(S,z)
for i in bits(mask):
    z=xor(RAW[j] for j in bits(M[i])); A=sum(1<<j for j in range(8)if z>>(10*j)&1023);B=(z>>(10*next(bits(A))))&1023
    assert sum(B<<(10*j) for j in bits(A))==z
    if ins(E,z):K.append((A,B,z))
assert len(K)==24
Y=[]
for x in X:
    if ins(E,x):Y.append(x)
assert len(Y)==5
class SAT:
    def __init__(self):self.n=0;self.cnf=[];self.xor=[]
    def var(self):self.n+=1;return self.n
    def row(self,n):return [self.var() for i in range(n)]
    def C(self,*a):self.cnf.append(list(a))
    def X(self,a,rhs=0):
        S=set()
        for q in a:
            if q<0:rhs^=1;q=-q
            if q in S:S.remove(q)
            else:S.add(q)
        V=sorted(S)
        if not V:
            if rhs:self.C()
            return
        self.xor.append(V if rhs else [-V[0],*V[1:]])
    def eq(self,a,b):
        t=self.var();self.X([t,a,b],1);return t
    def and_(self,a,b):
        t=self.var();self.C(-t,a);self.C(-t,b);self.C(t,-a,-b);return t
    def lt(self,A,B):
        p=self.var();self.C(p)
        for a,b in zip(A,B):
            self.C(-p,-a,b)
            p=self.and_(p,self.eq(a,b))
        self.C(-p)
    def save(self,path):
        with open(path,'w')as f:
            f.write(f'p cnf {self.n} {len(self.cnf)+len(self.xor)}\n')
            for y in self.cnf:f.write(' '.join(map(str,y))+' 0\n')
            for y in self.xor:f.write('x'+' '.join(map(str,y))+' 0\n')
if len(sys.argv)>1 and sys.argv[1]=='replay':
    C=json.loads(P.with_suffix('.json').read_text());m=set(int(v) for row in Path(sys.argv[2]).read_text().splitlines() if row.startswith('v ') for v in row.split()[1:] if int(v)>0)
    U=[sum(1<<k for k,u in enumerate(row)if u in m) for row in C['A']]
    V=[sum(1<<k for k,u in enumerate(row)if u in m) for row in C['B']]
    T=[(a,b,z)for a,b,z in K]+[(a,b,sum(b<<(10*j)for j in bits(a)))for a,b in zip(U,V)]
    piv={}
    for i,(_,_,z) in enumerate(T):
        v=1<<i
        while z:
            k=z.bit_length()-1
            if k not in piv:piv[k]=(z,v);break
            q,w=piv[k];z^=q;v^=w
        assert z
    out=[0]*32
    for i,z in enumerate(X):
        w=0
        while z:
            q,v=piv[z.bit_length()-1];z^=q;w^=v
        for k in bits(w):out[k]|=1<<i
    Z=[(a,b,w)for (a,b,_),w in zip(T,out)];assert all(w for a,b,w in Z)and calc(Z)==target
    P.with_suffix('.exact.json').write_text(json.dumps({'shape':[4,2,5],'terms':Z,'exact_coefficients':1600,'nonzeros':40},indent=2)+'\n')
    print('EXACT RANK32',len(Z))
    raise SystemExit
s=SAT();A=[s.row(8)for k in range(8)];B=[s.row(10)for k in range(8)]
for a,b in zip(A,B):s.C(*a);s.C(*b)
for i in [0,1,2,3,5,6]:s.lt(A[i][::-1]+B[i][::-1],A[i+1][::-1]+B[i+1][::-1])
D=[[s.and_(a,b)for a in x for b in y]for x,y in zip(A,B)]
T0=[s.row(5)for i in range(5)];F=[s.row(3)for i in range(5)]
for w in range(1,32):
    checks=s.row(5)
    for j,c in enumerate(checks):s.X([c]+[T0[i][j]for i in bits(w)])
    s.C(*checks)
for i in range(5):
    s.C(*F[i]);U=s.row(24)
    for j in range(80):
        s.X([D[i][j]]+[s.and_(F[i][p],D[p+5][j])for p in range(3)]+[k for k,(_,_,v)in zip(U,K)if v>>j&1]+[t for t,v in zip(T0[i],Y)if v>>j&1])
forms=[rem(S,1<<j)for j in range(80)]
Qcheck=[]
for i in range(5,8):
    check=s.row(47);Qcheck.append(check)
    for j,v in zip((p for p in range(80)if p not in S),check):s.X([v]+[u for u,k in zip(D[i],forms)if k>>j&1])
for p in range(1,8):
    def chk(j):
        v=s.var();s.X([v]+[Qcheck[i][j]for i in bits(p)]);return v
    s.C(*(chk(j)for j in range(47)))
if cuts:
    def contract(z,t,side):
        if side==0:return xor((z>>(10*k))&1023 for k in bits(t))
        return sum((((z>>(10*k))&t).bit_count()%2)<<k for k in range(8))
    check={};hist=[collections.Counter(),collections.Counter()]
    def vals(side,t):
        k=(side,t)
        if k not in check:
            G=A if side==0 else B
            v=s.row(8);check[k]=v
            for u, f in zip(v,G):s.X([u]+[f[i] for i in bits(t)])
        return check[k]
    for side in (0,1):
        for t in range(1,1<<([8,10][side])):
            E0={}
            for k in K:ins(E0,contract(k[2],t,side))
            c=[]
            for v in Y:
                x=contract(v,t,side)
                if ins(E0,x):c.append(x)
            hist[side][len(c)]+=1
            if c:
                V0=vals(side,t)
                for I in itertools.combinations(V0,9-len(c)):s.C(*I)
    count=0
    for a0 in range(1,256):
        E0=[contract(t[2],a0,0)for t in K]
        Y0=[contract(t,a0,0)for t in Y]
        for b0 in range(1,1024):
            if any((u&b0).bit_count()%2 for u in E0)or not any((u&b0).bit_count()%2 for u in Y0):continue
            v=vals(0,a0);w=vals(1,b0);s.C(*(s.and_(a,b)for a,b in zip(v,w)));count+=1
    print('lift contraction cuts',hist,'rank-one output tests',count)
s.save(P.with_suffix('.xcnf'));P.with_suffix('.json').write_text(json.dumps({'A':A,'B':B,'Kmask':mask,'K':K,'J_residual':Y,'vars':s.n,'cnf':len(s.cnf),'xor':len(s.xor)},indent=2)+'\n')
print('exact SAT dimension',s.n,'cnf',len(s.cnf),'xor equations',len(s.xor))
