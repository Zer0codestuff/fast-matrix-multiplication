"""Independent verifier for the exact single-product correction examples (standard Python)."""
from pathlib import Path
from math import gcd
from fractions import Fraction
from itertools import combinations
from functools import reduce
from hashlib import sha256
import json
D=Path(__file__).resolve().parent
S=(D/'seed.json').read_bytes()
assert sha256(S).hexdigest()=='3d628b407fbbae4dc43d768b86972fe7025342fc3dbd6e45d110894dcaff4eef'
M=json.loads(S)
assert M['n']==[7,7,9] and M['m']==313
U,V,W=[M[k] for k in ('u','v','w')]
# Check all 194481 matrix-tensor coefficients, including zeros.
T=[[[0]*63 for _ in range(63)] for _ in range(49)]
for u,v,w in zip(U,V,W):
    assert set(u+v+w)<={-1,0,1}
    us=[(i,x) for i,x in enumerate(u) if x]; vs=[(i,x) for i,x in enumerate(v) if x]; ws=[(i,x) for i,x in enumerate(w) if x]
    for i,x in us:
        for j,y in vs:
            tij=T[i][j]
            for k,z in ws:tij[k]+=x*y*z
for i in range(49):
 for j in range(63):
  for k in range(63):
   assert T[i][j][k]==int(i%7==j//9 and i//7==k%7 and j%9==k//7)
def sign_normal(w):
    s=next(x for x in w if x)
    return tuple(s*x for x in w)
states=sorted(set(map(sign_normal,W)))
assert len(states)==283
def get(path):
    checks=json.loads((D/path).read_text())['checks']
    # Construct H columns via the coefficient of W in output C(i,k).
    cols=[[sum(w[k*7+i]*l[i]*r[k] for i in range(7) for k in range(9)) for l,r in checks] for w in states]
    return checks,cols+[[int(t==j) for j in range(len(checks))] for t in range(len(checks))]
def rational(path):
    H,cols=get(path);assert len(H)==2
    for v in cols:assert any(v)
    det=[v[0]*w[1]-v[1]*w[0] for v,w in combinations(cols,2)]
    assert all(det) and all(t%65537 for t in det)
    return dict(checks=2,main=313,no_fault=320,at_most_one_fault=327,two_column_determinants=len(det),mod65537=True)
def bezout(row):
    def ext(a,b):
        if not b:return(abs(a),1 if a>=0 else -1,0)
        d,s,t=ext(b,a%b);return(d,t,s-(a//b)*t)
    acc=0;x=[]
    for z in row:
        acc,s,t=ext(acc,z);x=[s*q for q in x]+[t]
    assert sum(a*b for a,b in zip(x,row))==acc==1
    return x
def basis_dot(x,y):return sum(u*v for u,v in zip(x,y))
def main_univ(file):
    H,cols=get(file); t=len(H)
    assert all(abs(q)<=1 for row in H for v in row for q in v)
    Bez=[bezout(c) for c in cols]; minors=0
    for c,d in combinations(cols,2):
        divisors=(c[i]*d[j]-c[j]*d[i] for i,j in combinations(range(t),2))
        assert reduce(gcd,divisors,0)==1;minors+=1
    early=next(ss for k in range(1,t+1) for ss in combinations(range(t),k) if all(gcd(*(c[i] for i in ss))==1 for c in cols[:283]))
    # A and B have noncommuting 2x2 integer matrix entries reduced mod 6.
    # Encode the four entries in tuples during physical multiplication.
    rng=__import__('random').Random(62713)
    Q=6
    def add(x,y):return tuple((a+b)%Q for a,b in zip(x,y))
    def sc(q,x):return tuple((q*a)%Q for a in x)
    def mul(x,y):
        a,b,c,d=x;e,f,g,h=y
        return tuple(v%Q for v in (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))
    zero=(0,)*4
    def lin(cs,xs):return tuple(sum(c*x[z] for c,x in zip(cs,xs))%Q for z in range(4))
    A=[tuple(rng.randrange(Q) for j in range(4)) for i in range(49)]
    B=[tuple(rng.randrange(Q) for j in range(4)) for i in range(63)]
    assert any(mul(a,b)!=mul(b,a) for a,b in zip(A,B))
    main=[mul(lin(u,A),lin(v,B)) for u,v in zip(U,V)]
    C=[lin([w[k] for w in W],main) for k in range(63)]
    naive=[lin([1]*7,[mul(A[i*7+j],B[j*9+k]) for j in range(7)]) for k in range(9) for i in range(7)]
    assert C==naive
    aux=[];projs=[]
    for l,r in H:
        aux.append([mul(lin(l,[A[i*7+j] for i in range(7)]),lin(r,B[9*j:9*j+9])) for j in range(7)])
        projs.append([l[i]*r[k] for k in range(9) for i in range(7)])
    assert all(lin([1]*7,terms)==lin(proj,C) for terms,proj in zip(aux,projs))
    # Decode s = measured main projection minus auxiliary sum with no division.
    # A corrupted auxiliary product contributes -e times a coordinate vector.
    # For speed test all single products using a cache indexed by syndrome.
    cache={}
    def decode(s):
        key=tuple(s)
        if key in cache:return cache[key]
        for j,(c,b) in enumerate(zip(cols,Bez)):
            err=lin(b,s)
            if all(sc(h,err)==val for h,val in zip(c,s)):
                fix=[sc(w,err) for w in states[j]] if j<283 else [zero]*63
                cache[key]=fix;return fix
        raise AssertionError('No valid syndrome')
    good=[lin(proj,C) for proj in projs]
    E=[(3,0,3,0),(2,0,4,0),(1,4,0,3)]
    for err in E:
        for i in range(len(W)+7*t):
            bad=list(C);ck=list(good)
            if i<len(W):bad=[add(x,sc(k,err)) for x,k in zip(bad,W[i])]
            else:
                ci=(i-len(W))//7
                ck[ci]=add(ck[ci],err)
            synd=[add(lin(p,bad),sc(-1,ch)) for p,ch in zip(projs,ck)]
            fix=decode(synd); assert [add(v,sc(-1,f)) for v,f in zip(bad,fix)]==C
    return dict(checks=t,main=313,output_classes=283,two_column_unimodular_witnesses=minors,early_rows_zero_based=early,no_fault=313+7*len(early),at_most_one_fault=313+7*t,noncommuting_Z6_fault_injections=(313+7*t)*len(E))
if __name__=='__main__':
    data={'tensor_eq':49*63*63,'rational':rational('rational.json')}
    for name in ('universal11','universal10','universal9'):
        if (D/(name+'.json')).exists():data[name]=main_univ(name+'.json')
    print(json.dumps(data,indent=2))
