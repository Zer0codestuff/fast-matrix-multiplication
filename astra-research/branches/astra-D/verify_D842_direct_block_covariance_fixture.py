#!/usr/bin/env python3
"""Independent actual-node covariance replay; tests two-inner-coordinate forcing."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import ast,json
from verify_D823_DPS48_stochastic_rounding_variance import vvmap

def direct(txt,mean,C,out,u):
 B=[r.copy() for r in C]; M=mean.copy(); N=len(M)
 T={f'i{j}':{j:Q(1)}for j in range(N)}
 def scale(v,s):return {j:s*x for j,x in v.items()if s*x}
 def e(u0):
  if isinstance(u0,ast.Name):return T[u0.id].copy()
  if isinstance(u0,ast.UnaryOp):
   assert isinstance(u0.op,(ast.USub,ast.UAdd));return scale(e(u0.operand),-1 if isinstance(u0.op,ast.USub)else 1)
  assert isinstance(u0,ast.BinOp)
  l=e(u0.left)
  if isinstance(u0.op,(ast.Mult,ast.Div)):
   assert isinstance(u0.right,ast.Constant)
   return scale(l,Q(u0.right.value)if isinstance(u0.op,ast.Mult)else Q(1,u0.right.value))
  assert isinstance(u0.op,(ast.Add,ast.Sub))
  for i,q in e(u0.right).items():l[i]=l.get(i,Q(0))+(-q if isinstance(u0.op,ast.Sub)else q)
  l={i:q for i,q in l.items()if q}
  # New actual stochastic node Z=(1±u)*sum_i l_i X_i, with a fresh unbiased coin.
  j=len(M);m=sum(q*M[i]for i,q in l.items());cross=[sum(q*B[i][k]for i,q in l.items())for k in range(j)]
  var=sum(q*cross[i]for i,q in l.items())
  for row,c in zip(B,cross):row.append(c)
  B.append(cross+[var+u*u*(var+m*m)]);M.append(m)
  return {j:Q(1)}
 for l in txt.splitlines():
  j,t=l[:-1].split(':=');T[j]=e(ast.parse(t,mode='eval').body)
 V=[T['o'+str(i)]for i in range(out)]
 return [sum(c*M[i]for i,c in t.items())for t in V],[[sum(a*b*B[i][j]for i,a in t.items()for j,b in u0.items())for u0 in V]for t in V]

def zero(n):return [[Q(0)]*n for j in range(n)]
def dot(A,B):return sum(x*y for a,b in zip(A,B)for x,y in zip(a,b))

def main():
 txt=[Path(f'D818-public-accurate48-{tag}.slp').read_text()for tag in 'LRP'];u=Q(1,16);n=48
 W=vvmap(txt[2],48,16,u)[0];out=[]
 for kind in range(3):
  mu=[Q(0)]*n;C=zero(n);raw_gram=zero(n)
  t0,t1=None,None
  for k in range(2):
   a=[Q(((2*i+1)*(i+1+k*(kind+1)))%13-6)for i in range(16)]
   b=[Q(((3*i+2)*(i+3+k*(kind+1)))%11-5)for i in range(16)]
   if kind==1:
    if k==0:t0,t1=a.copy(),b.copy()
    else:a,b=t0,[-x for x in t1]
   if kind==0 and k==1:b=[Q(0)]*16
   A,CA=direct(txt[0],a,zero(16),n,u);B,CB=direct(txt[1],b,zero(16),n,u)
   ma=[p*q for p,q in zip(A,B)];mu=[x+y for x,y in zip(mu,ma)]
   for i,j in product(range(n),repeat=2):
    z=CA[i][j]*B[i]*B[j]+CB[i][j]*A[i]*A[j]+CA[i][j]*CB[i][j]
    C[i][j]+=z;raw_gram[i][j]+=ma[i]*ma[j]
  T,CT=direct(txt[2],mu,C,16,u);G=[[a*b for b in mu]for a in mu]
  if kind==1:assert not any(mu) and any(c for row in C for c in row) and G!=raw_gram
  for i,(w,_,L) in enumerate(W):
   perturb=dot(C,[[L[r][s]+a*b for s,b in enumerate(w)]for r,a in enumerate(w)])
   exact=dot(G,L)
   assert CT[i][i]==exact+perturb
  out.append(dict(fixture=kind,independent_final_variance_equalities=16,exposed_input_positions=2,
                  exact_child_product_vector_zero=not any(mu),distinct_exact_and_coordinate_grams=(G!=raw_gram)))
 Path('verify-D842-direct-block-covariance-fixture.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True)
if __name__=='__main__':main()
