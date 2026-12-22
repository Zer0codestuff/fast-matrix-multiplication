"""Independently verify the pinned rational 6^3 portal, then isolate per-term trace polynomials."""
import collections,gzip,json,math,hashlib,itertools
from fractions import Fraction as Q
from pathlib import Path
import sympy as sp
ROOT=Path("A1236/portal_input")
files=['portal9.fmm.gz','stock.fmm.gz','twelve-chart.json.gz','graph-and-faces.json']
known=['138a8e07c717f352e30475402bc1874a8022cf90','19e091970e096b74ea74e19e0398683a9f417117','d6e93a0c302625b1973c2ac1f4e929eb460d38d8','8193b0a8a1c629a19a2c6cafcb892c06c45de6b7']
for f,sha in zip(files,known):
    b=(ROOT/f).read_bytes()
    assert hashlib.sha1(f'blob {len(b)}'.encode()+b'\0'+b).hexdigest()==sha
def parse(src):
    with gzip.open(ROOT/src,'rt')as f:
        hh=f.readline().split();assert hh==['FMMQ1','6','6','6','153']
        U=[]
        for l in f:
            it=iter(map(int,l.split()));w=Q(next(it),next(it));fs=[]
            for b in range(3):
                d={next(it):next(it)for _ in range(next(it))}
                assert d and all(0<=j<36 and d[j]for j in d)
                fs.append(d)
            assert next(it,None)is None
            fs[0]={x:w*y for x,y in fs[0].items()};U.append(fs)
    assert len(U)==153
    return U
def tensor(U):
    got=collections.defaultdict(Q)
    for D in U:
        for i,j,k in itertools.product(*[list(P)for P in D]):
            got[i,j,k]+=D[0][i]*D[1][j]*D[2][k]
    want={(a*6+b,b*6+c,c*6+a):1 for a,b,c in itertools.product(range(6),repeat=3)}
    assert all(got.get(k,0)==v for k,v in want.items())
    assert sum(bool(v)for v in got.values())==216
    return 36**3
def trace(D):
    A,B,C=D
    return sum(a*B.get((i%6)*6+c,0)*C.get(c*6+i//6,0)
               for i,a in A.items()for c in range(6))
U=parse('portal9.fmm.gz');V=parse('stock.fmm.gz')
print('exact dense domains',tensor(U),tensor(V),'portal traces',collections.Counter(map(trace,U)),flush=True)
A=json.load(gzip.open(ROOT/'twelve-chart.json.gz','rt'))
G=json.load(open(ROOT/'graph-and-faces.json'))
assert A['base']==[1]*6+[0]+[1]*5 and len(G['maximal_faces'])==144
Exp=tuple(range(12));q=tuple(2*(j==6)for j in Exp)
def exsum(x,y):return tuple(a+b for a,b in zip(x,y))
b=[[[{} for i in range(36)]for j in range(3)]for k in range(153)]
for ex,terms in A['tape']:
    w=tuple(ex)
    for (i,j,k),v in terms:
        assert w not in b[i][j][k]
        b[i][j][k][w]=Q(v)
def ev(v,z):
    return sum(a*math.prod(Q(q)**b for q,b in zip(z,x))for x,a in v.items())
def evaluate(z):
    D=1-Q(z[6])**2
    assert D!=0
    return [[{k:u/D for k,v in enumerate(y)if (u:=ev(v,z))}
             for y in row]for row in b]
def norm(row):
    z=[min(q)for q in row];c=[q[i]for q,i in zip(row,z)]
    return [{i:v*c[1]*c[2]for i,v in row[0].items()},*[{i:v/cc for i,v in q.items()}for q,cc in zip(row[1:],c[1:])]]
assert list(map(norm,evaluate(A["base"])))==list(map(norm,U))
assert tensor(evaluate([2,-1,Q(1,2),1,-2,1,Q(2,3),1,-1,2,1,-1]))==36**3
p=[]
for i,Y in enumerate(b):
    h=collections.defaultdict(Q)
    for a,c,d in itertools.product(range(6),repeat=3):
        F=(Y[0][6*a+c],Y[1][6*c+d],Y[2][6*d+a])
        if not all(F):continue
        for xyz in itertools.product(*F):
            mul=math.prod(t[k]for t,k in zip(F,xyz))
            h[exsum(exsum(*xyz[:2]),xyz[2])]+=mul
    p.append({k:v for k,v in h.items()if v})
base_trace=[ev(v,A['base'])for v in p]
assert base_trace==list(map(trace,U))
tc=collections.defaultdict(Q)
for V in p:
    for expo,v in V.items():tc[expo]+=v
assert {k:v for k,v in tc.items()if v}=={tuple(i*qj for qj in q):216*((-1)**i)*math.comb(3,i)for i in range(4)}
D3={tuple(i*qj for qj in q):((-1)**i)*math.comb(3,i)for i in range(4)}
constant=[];moving=[];zeros=[]
X=sp.symbols('s:12')
for i,Q0 in enumerate(p):
    old=base_trace[i]
    if Q0=={k:old*v for k,v in D3.items()if old}:
        constant.append(i);continue
    moving.append(i)
    for j in Exp:
        t=sp.Symbol('t')
        z=list(A['base']);z[j]=t
        v=sp.factor(sum(a*sp.prod(sp.sympify(q)**b for q,b in zip(z,x))for x,a in Q0.items()))
        num,den=v.as_numer_denom()
        if not num:zeros.append((i,j,'identically'));continue
        for val in sp.polys.polytools.ground_roots(num,t):
            if (j==6 and val in(-1,1))or (j!=6 and val==0):continue
            pp=list(A['base']);pp[j]=val
            assert not ev(Q0,pp)
            zeros.append((i,j,str(val)))
print('trace constant',len(constant),'moving',moving,'one-axis rational zero',zeros,flush=True)
# Serialize detached exact coefficient data for downstream algebra and independent replay.
out=dict(commit='458fcf82dcc4d3cf482bd939202715054240e3f7',terms=153,
         exact_portal_positions=36**3,exact_stock_positions=36**3,additional_chart_check_positions=36**3,
         trace_constant=constant,trace_moving=moving,one_axis_zeros=zeros,
         trace_polynomials=[[[list(z),str(w)]for z,w in sorted(t.items())]for t in p])
with Path('FMM-A1236-pinned-portal-153-independent-Brent-and-traces.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
