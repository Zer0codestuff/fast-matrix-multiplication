"""Finite genus-zero replay of RR multiplication and ordinary signed masked gates."""
from collections import defaultdict
from itertools import product
from pathlib import Path
from random import Random
import json
HERE=Path(__file__).parent
ADD=[[((a+b)%3)+3*((a//3+b//3)%3)for b in range(9)]for a in range(9)]
NEG=[(-a)%3+3*((-(a//3))%3)for a in range(9)]
MU=[[((a%3)*(b%3)-(a//3)*(b//3))%3+3*(((a%3)*(b//3)+(a//3)*(b%3))%3)
     for b in range(9)]for a in range(9)]
Z=(0,)*5;ONE=(1,0,0,0,0);TH=(0,1,0,0,0)
def a(x,y):return tuple(ADD[u][v]for u,v in zip(x,y,strict=True))
def neg(x):return tuple(NEG[u]for u in x)
def sc(c,x):return tuple(MU[c][u]for u in x)
def red(f,G):
 f=list(f)
 for j in range(len(f)-1,4,-1):
  u=f[j]
  if u:
   for i in range(5):f[j-5+i]=ADD[f[j-5+i]][NEG[MU[u][G[i]]]]
 return tuple((f+[0]*5)[:5])
def poly(x,y):
 p=[0]*(len(x)+len(y)-1)
 for i,u in enumerate(x):
  for j,v in enumerate(y):p[i+j]=ADD[p[i+j]][MU[u][v]]
 return p
def mul(x,y,G):return red(poly(x,y),G)
def power(x,h,G):
 v=ONE
 while h:
  if h&1:v=mul(v,x,G)
  h//=2;x=mul(x,x,G)
 return v
def ev(v,x):
 t=0
 for u in reversed(v):t=ADD[MU[t][x]][u]
 return t
def gcd(a,b):
 def trim(x):
  while x and not x[-1]:x.pop()
  return x
 a,b=trim(list(a)),trim(list(b))
 while b:
  vi=next(v for v in range(1,9)if MU[v][b[-1]]==1)
  while len(a)>=len(b):
   h=len(a)-len(b);q=MU[a[-1]][vi]
   for j,z in enumerate(b):a[h+j]=ADD[a[h+j]][NEG[MU[q][z]]]
   trim(a)
  a,b=b,a
 return a
G=None
for c,b in product(range(1,9),repeat=2):
 F=(c,b,0,0,0,1)
 if power(TH,9**5,F)==TH and len(gcd(F,a(power(TH,9,F),neg(TH))))==1:
  G=F;break
assert G
R=9**5
mm=lambda x,y:mul(x,y,G)
pw=lambda x,e:power(x,e,G)
# Choose omega^2 non-square with z=(polynomial degree 1,1) of norm one.
for c,b in product(range(9),range(1,9)):
 z0=(c,b,0,0,0);om=a(mm(z0,z0),neg(ONE))
 if om!=Z and pw(om,(R-1)//2)==neg(ONE):break
else:raise AssertionError
def ma(x,y):return a(x[0],y[0]),a(x[1],y[1])
def mn(x):return neg(x[0]),neg(x[1])
def msub(x,y):return ma(x,mn(y))
def msc(c,x):return sc(c,x[0]),sc(c,x[1])
def mprod(x,y):
 return (a(mm(x[0],y[0]),mm(om,mm(x[1],y[1]))),
         a(mm(x[1],y[0]),mm(x[0],y[1])))
def conj(x):return x[0],neg(x[1])
f=lambda x:mn(conj(x))
z=(z0,ONE);u=f(z);MONE=(ONE,Z)
assert mprod(z,conj(z))==MONE and mprod(u,f(u))==mn(MONE)
P=(0,1,2,3)
def interp(values):
 out=[0]*4
 for j,t in enumerate(P):
  h=[1];d=1
  for i,t2 in enumerate(P):
   if i!=j:
    h=poly(h,[NEG[t2],1]);d=MU[d][ADD[t][NEG[t2]]]
  dinv=next(c for c in range(1,9)if MU[c][d]==1)
  for i,b in enumerate(h):out[i]=ADD[out[i]][MU[MU[values[j]][dinv]][b]]
 assert tuple(ev(out,t)for t in P)==tuple(values)
 return tuple(out+[0])
def pe(z):return tuple((ev(z[0],t),ev(z[1],t))for t in P)
V=[interp((a,a,b,b))for a,b in product(range(3),repeat=2)]
assert len(set(V))==9 and V[0]==Z
assert any(v[3] for v in V)
tt=[]
z_eval=pe(z)
for i in range(2):
 values=tuple(MU[2 if j%2==0 else 1][r[i]]for j,r in enumerate(z_eval))
 tt.append(interp(values))
prodP=[1]
for v in P:prodP=poly(prodP,[NEG[v],1])
rng=Random(34419)
def randr():return tuple(rng.randrange(9)for _ in range(5))
def randQ():return randr(),randr()
def sparse(t):return (0,0) in pe(t)
def type_of(line,pt):return msub(pt[0],f(line[0]))
def offset(line,pt):return msub(msub(pt[1],mprod(line[0],pt[0])),line[1])
def zm(x,y):return tuple(sum(x[2*(i//2)+k]*y[2*k+i%2]for k in range(2))for i in range(4))
def za(*x):return tuple(sum(a)for a in zip(*x))
def zs(c,x):return tuple(c*a for a in x)
def data():return [tuple(rng.randint(-3,3)for _ in range(4))for _ in range(3)]
assert zm((0,1,0,0),(0,0,1,0))!=zm((0,0,1,0),(0,1,0,0))
keys=set();bank={};dataA={};dataB={};cross_checks=0;mat_checks=0;mult_identity=0
offs={msc(1,(mm(l,l),Z)) for l in V if l!=Z} # -1/2 = 1 in F3.
assert len(offs)==4
for shift in product(range(9),repeat=2):
 t=(a(tt[0],sc(shift[0],prodP)),a(tt[1],sc(shift[1],prodP)))
 for j,(zj,tj) in enumerate(zip(pe(z),pe(t))):
  assert tuple(MU[2 if j%2==0 else 1][v]for v in tj)==zj
 for l in V[1:]:
  q=mprod(z,(l,Z));want=tuple(tuple(MU[ev(l,P[j])][vv]for vv in zj)for j,zj in enumerate(z_eval))
  assert pe(q)==want and sparse(ma(t,q));mult_identity+=4
 for sample in range(3):
  a0=randQ();b0=randQ()
  nu=msc(1,msub(ma(f(a0),t),mprod(mprod(f(u),conj(u)),a0)))
  c=mprod(f(u),conj(u)) # Norm(u)=1, so conj(u)=inverse.
  A=[];B=[];rows=[];cols=[]
  for l in V:
   slope=ma(a0,mprod(u,(l,Z)))
   x=ma(f(slope),t)
   assert ma(mprod(c,slope),nu)==x
   b=msub(msub(b0,mprod(nu,slope)),msc(2,mprod(c,mprod(slope,slope))))
   y=ma(mprod(slope,x),b);line,pt=(slope,b),(x,y)
   assert type_of(line,pt)==t and offset(line,pt)==(Z,Z)
   assert (line,pt) not in keys;keys.add((line,pt))
   if line not in dataA:dataA[line]=data()
   if pt not in dataB:dataB[pt]=data()
   rows.append(line);cols.append(pt);A.append(dataA[line]);B.append(dataB[pt])
  assert len(set(rows))==len(set(cols))==9
  for i,j in product(range(9),repeat=2):
   if i==j:continue
   l=a(V[j],neg(V[i]));d0=offset(rows[i],cols[j])
   assert d0==(mm(l,l),Z) and d0 in offs and sparse(type_of(rows[i],cols[j]))
   cross_checks+=1
  def C(i,j):return (i//3*j+i%3)%3
  for i in range(9):
   labels={j:next((h for h in range(2)if C(i,h)==C(j,h)),None) for j in range(9)if i!=j}
   pA={j:h for j,h in labels.items()if h is not None};pA[i]=2
   pB={j:(h,1)for j,h in pA.items()};pB[i]=(2,-1)
   groups=[([j for j in range(9)if C(i,h)==C(j,h)],h)for h in range(2)]
   raw=zs(-1,zm(za(*(A[j][h]for j,h in pA.items())),
                 za(*(zs(s,B[j][h])for j,(h,s) in pB.items()))))
   correction=defaultdict(int)
   for Q,h in groups:
    raw=za(raw,zm(za(*(A[j][h]for j in Q)),za(*(B[j][h]for j in Q))))
    for j,k in product(Q,repeat=2):correction[j,k,h,h]+=1
   for (j,h),(k,(s,coeff)) in product(pA.items(),pB.items()):
    correction[j,k,h,s]-=coeff
   for (j,k,h,s),coef in correction.items():
    if j==k:
     assert coef==int(j==i and h==s)
    elif coef:
     assert coef in (-1,1)
     pair=(rows[j],cols[k],h,s);z1=zm(A[j][h],B[k][s])
     if pair in bank:assert bank[pair]==z1
     else:bank[pair]=z1
     raw=za(raw,zs(-coef,bank[pair]))
   assert raw==za(*(zm(A[i][h],B[i][h])for h in range(3)))
   mat_checks+=1
report=dict(base=9,high_place_degree=5,field_polynomial=G,quadratic_basis_square=om,
            local_A_degree=1,local_B_degree=3,rank_code_positions=len(V),types=81,
            RR_product_evaluation_checks=mult_identity,quotient_cross_geometry_checks=cross_checks,
            verified_ordered_M2Z_outputs=mat_checks,literal_bank_terms_seen=len(bank))
print(report)
(HERE/'RIEMANN-ROCH-POLYNOMIAL-WIDTH-AFFINE-MASK-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')
