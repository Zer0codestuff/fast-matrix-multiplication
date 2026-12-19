"""Independent polynomial multiplication of the characteristic-two Laurent witness."""
from pathlib import Path
from itertools import product
import hashlib,json
P=Path(__file__).parent

def mul(x,y):
 c=0
 while y:
  z=y&-y;y^=z;c^=x<<(z.bit_length()-1)
 return c

def run():
 J=json.loads((P/'context_certificate.json').read_text());D=json.loads((P/'d4_certificate.json').read_text());R=json.loads((P/'border_tangent.json').read_text());assert R['first_order_exists'];F={}
 for k,axis,*data in R['parameters_used']:F.setdefault(k,[]).append((axis,data))
 T=[0]*1296;calls=[]
 for l,((v,u,w),Q) in enumerate(zip(D['factors'],J['contexts'],strict=True)):
  u=[z&1 for z in u];v=[z&1 for z in v];A=[[int(i==Q[j])for j in range(2)]for i in range(9)];B=[[int(j==Q[i])for j in range(9)]for i in range(2)]
  for axis,data in F.get(l,[]):
   assert w%2
   if axis=='u':u[data[0]]^=2
   elif axis=='v':v[data[0]]^=2
   else:
    i,j=data
    if j in Q:A[i][Q.index(j)]^=2
    else:B[Q.index(i)][j]^=2
  shift=0 if w&1 else 1;coef=1 if w&1 else (w//2)&1;calls.append(dict(U=u,V=v,left=A,right=B,weight_exponent=shift-1,weight=coef))
  for s,r,j,k in product(range(4),range(4),range(9),range(9)):
   # Entries are bit polynomials; global accumulator uses bit 0 for Laurent power −1.
   y=mul(A[j][0],B[0][k])^mul(A[j][1],B[1][k]);x=mul(mul(u[s],v[r]),y);T[((s*4+r)*9+j)*9+k]^=(coef*x)<<shift
 for s,r,j,k in product(range(4),range(4),range(9),range(9)):
  w=T[((s*4+r)*9+j)*9+k];assert not (w&1);assert (w>>1)&1==int(s==r and j==k)
 N=[sum(z>>j&1 for z in T)for j in range(5)];assert N[:2]==[0,36];G=dict(exponents=[-1,0,1,2,3],nonzero_coefficients=N,all_checked=len(T)*5,calls=len(calls),terms=[x for x in calls],witness_sha256=hashlib.sha256((P/'border_tangent.json').read_bytes()).hexdigest());
 return G
if __name__=='__main__':print(json.dumps(run(),indent=2))
