from binary312_trade_census import *
from fractions import Fraction
def basis(v):
    B={}
    for x in v:
        while x:
            m=x.bit_length()-1
            if m not in B:B[m]=x;break
            x^=B[m]
    return B
A,T,*_ = load_all()
H=json.loads((a/'FMM-A209-local-native-D13-Hensel.json').read_bytes())
K=H['unchanged_native_slots'];J=H['anchors']
assert A[:275]==[T[i] for i in K]
def result(T):
    R=exact(T);S=[]
    for h in range(3):
        others=[i for i in range(3) if i!=h]
        Q=[(u[h],u[others[0]]*D[others[1]]+u[others[1]]) for u in R]
        B=[0]*D[h]
        for x,y in Q:B[x]^=1<<y
        S.append(len(basis(B)))
    return S
P=A[275:]
print('patch factor ranks', [len(basis([p[h] for p in P])) for h in range(3)],'flattening',result(P))
print('global flattening',result(A))
for h in range(3):
  B=basis(t[h] for t in P)
  def rem(x):
    while x:
      i=x.bit_length()-1
      if i not in B:break
      x^=B[i]
    return x
  print('mode same span external',h,[i for i in range(275) if not rem(A[i][h])])
N0=json.loads(files[0].read_bytes())
import sympy as sp
from sympy.polys.matrices import DomainMatrix as DM
U=[N0[k][275:] for k in 'uvw']
print('Q patch factors',[DM.from_Matrix(sp.Matrix(g)).rank() for g in U])
for h in range(3):
  C=[U[i] for i in range(3) if i!=h]
  Z=[[u*v for u,v in product(a,b)]for a,b in zip(*C)]
  print('Q pair Khatri rank',h,DM.from_Matrix(sp.Matrix(Z)).rank())
