"""Validate all new paired atoms by reconstruction in the original rational physical span."""
import json,math
from pathlib import Path
import sympy as sp
Z=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'));G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
assert Z['helpers']==G['helpers'] and Z['axis']==G['side']==1
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def prim(w):
    d=math.lcm(*(int(sp.denom(x))for x in w));u=[int(x*d)for x in w];g=math.gcd(*u)
    h=g if next(x for x in u if x)>0 else -g
    return tuple(x//h for x in u)
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
B=[(tuple(u),tuple(v))for u,v in Z['bank']];d,e=map(len,B[0])
X,Y=map(read,(Z['bank_coordinates'],Z['target_coordinates']))
P=st([(sp.Matrix(x)*sp.Matrix(y).T).reshape(d*e,1)for x,y in B],d*e)
J=list(X.rref()[1]);U=P[:,J]*X[:,J].inv();assert U*X==P
I=list(U.T.rref()[1]);U0=U[I,:].inv()
D=[(tuple(u),tuple(v))for u,v in G['new_exact_dyads']];assert len(D)==len(set(D)) and not set(D)&set(B)
V=st([(sp.Matrix(x)*sp.Matrix(y).T).reshape(d*e,1)for x,y in D],d*e)
K=U0*V[I,:];assert U*K==V
X=X.row_join(K);B=B+D
N=st(Y.T.nullspace(),Y.rows).T;Q=N*X
L=[prim(Q[:,j])if any(Q[:,j])else (0,)*Q.rows for j in range(Q.cols)]
Wv=sorted(set(x for x in L if any(x)));w=[sum(x==q for x in L)for q in Wv];zero=sum(not any(x)for x in L)
o=dict(helpers=Z['helpers'],axis=1,slice_rank=Z['slice_rank'],quotient_rank=Q.rows,target=Z['target'],budget=Z['budget'],
       bank=B,old_bank_size=len(Z['bank']),new_verified=len(D),quotient_rows=L,quotient_classes=Wv,cohort_weights=w,free_zero=zero,
       bank_coordinates=write(X),target_coordinates=write(Y))
with Path('FMM-A1163-merged-saturated-segre-bank-1.json').open('x')as file:json.dump(o,file,separators=(',',':'));file.write(chr(10))
t=set(map(tuple,Z['quotient_classes']));l0=[j for j in range(len(Z['bank']),len(B))if not any(L[j])]
print(dict(helpers=Z['helpers'],bank=len(B),new_verified=len(D),zero_quotient_atoms=zero,new_zero_quotient=l0,quotient_classes=len(Wv),
           new_classes=sum(x not in t for x in Wv),same_class_new_atoms=sum(x in t for x in L[len(Z['bank']):] if any(x))),flush=True)
