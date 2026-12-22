#!/usr/bin/env python3
"""Exact quadratic field dual certificates for globally optimal unrestricted term weights."""
from verify_D818_DPS48_signed_forward_error import *
from functools import lru_cache
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy import QQ,sqrt
K=QQ.algebraic_field(sqrt(6))
z=K.from_sympy(sqrt(6))
@lru_cache(None)
def c(q):return K.convert(Q(q))
def diag(a):
 return DomainMatrix([[u if i==j else K.zero for j,u in enumerate(a)]for i in range(len(a))],(len(a),len(a)),K)
def asA(row):return DomainMatrix([[c(x)for x in r]for r in row],(len(row),len(row[0])),K)
def scale(A,t):return A.scalarmul(t)

def sign(u):
 T=[Q(str(a))for a in u.to_list()]
 T=[Q(0)]*(2-len(T))+T
 b,a=T
 if b==0:return int(a>0)-int(a<0)
 if a==0 or a*b>0:return int(b>0)-int(b<0)
 d=a*a-6*b*b; assert d
 return (int(a>0)-int(a<0))*(int(d>0)-int(d<0))

def psd(A):
    a=[r.copy() for r in A.to_list()];n=len(a);i=0
    while i<n:
       for j in range(i,n):
          assert sign(a[j][j])>=0,('negative diagonal',i,j)
       k=next((k for k in range(i,n)if a[k][k]),None)
       if k is None:
          assert all(not a[k][j] for k in range(i,n)for j in range(i,n))
          return i
       a[i],a[k]=a[k],a[i]
       for row in a:row[i],row[k]=row[k],row[i]
       p=a[i][i]
       for j in range(i+1,n):
          if a[j][i]:
            t=a[j][i]/p
            for k in range(i+1,n):
              if a[k][i]:a[j][k]-=t*a[k][i]
       i+=1
    return n

def projector_weight_diagonal(H,D,top):
    F=scale(diag([K.one/w for w in D]),top)-H
    rank=psd(F)
    assert rank<48
    DT=diag(D)
    rightnull=(H*DT-scale(diag([K.one]*48),top)).nullspace().transpose()
    assert rightnull.shape==(48,48-rank)
    vv=rightnull.transpose()*DT*rightnull
    Inv=vv.inv()
    YY=(rightnull*Inv*rightnull.transpose()).to_list()
    ans=[D[i]*YY[i][i]/c(48-rank)for i in range(48)]
    assert sum(ans,K.zero)==K.one and all(sign(x)>=0 for x in ans)
    return ans,rank

def main():
 T=load();A,P=grams(T)
 ct=[sum(a*a for a in c0)for c0 in A[2]]
 r=(c(6)+c(5)*z)/c(14)
 a=[c(x)*(r if i<32 else K.one)for i,x in enumerate(ct)]
 Hpair=asA([[u*v for u,v in zip(x,y)]for x,y in zip(P[0],P[1])])
 Hsingle=asA(P[2])
 lambda_p=c(16)+c(7)*z
 lambda_s=(c(-4)+c(35)*z)/c(19)
 pc,p_rank=projector_weight_diagonal(Hpair,a,lambda_p)
 sc,s_rank=projector_weight_diagonal(Hsingle,[K.one/w for w in a],lambda_s)
 assert (p_rank,s_rank)==(46,44), (p_rank,s_rank)
 assert pc==sc
 assert all(pc[t]==pc[0]for t in range(32)) and all(pc[t]==pc[32]for t in range(32,48))
 assert lambda_p*lambda_s==c(74)+c(28)*z
 S=lambda_p*lambda_s
 assert sign(S-c(Q('3.45556449')**4))>0 and sign(c(Q('3.45556450')**4)-S)>0
 o=dict(exact_weight_ratio=str(K.to_sympy(r)),pair_top=str(K.to_sympy(lambda_p)),single_top=str(K.to_sympy(lambda_s)),
        pair_psd_rank=p_rank,single_psd_rank=s_rank,all_48_logweight_gradient_coordinates_zero=True,
        normalized_projector_diagonals_per_label=[str(K.to_sympy(pc[0])),str(K.to_sympy(pc[32]))],
        exact_optimized_macro_factor_squared=str(K.to_sympy(S)),exact_base_interval=['3.45556449','3.45556450'],
        scope='Optimizes all 48 positive term weights, fixed public gauge, singleton C only.')
 Path('verify-D821-DPS48-exact-optimal-signed-weights.json').write_text(json.dumps(o,indent=2)+'\n')
 print(json.dumps(o))
if __name__=='__main__':main()
