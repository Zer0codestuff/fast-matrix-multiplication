from collections import Counter
import itertools as I, math, json

def local(p):
 W=range(p); F=math.factorial
 A={}; C={}; B={}; D={}
 for t,a,y in I.product(W,repeat=3):
  k=a-y
  if k>=0:
   c=pow(t,k,p)*pow(F(k),-1,p)%p
   if c: A[t,a,y]=(2*k+p-1-a,c)
 for b,y,z in I.product(W,repeat=3):
  if z==y+b:B[b,y,z]=F(z)//F(y)%p
 for d,r,w in I.product(W,repeat=3):
  if w==r+p-1-d:D[d,r,w]=F(w)//F(r)%p
 for t,z,w,i,j in I.product(W,repeat=5):
  k=z-i; l=w-j
  if min(k,l)<0:continue
  cn=-pow(-t,k+l,p)*pow(F(k)*F(l),-1,p)%p
  if cn:C[t,z,w,i,j]=(i+j+2*k+2*l,cn)
 return A,B,C,D

def check(p,literal):
 W=range(p); A,B,C,D=local(p)
 nz=0; max_degree=0; errors=Counter(); words=0; grouped={}
 if not literal:
  def shift(b,d,a,c,i,j):
   for t,y,r in I.product(W,repeat=3):
    z=y+b; w=r+p-1-d
    a0=A.get((t,a,y)); a1=A.get((t,c,r)); c0=C.get((t,z,w,i,j))
    if a0 and a1 and c0:
     yield a0[0]+a1[0]+c0[0], a0[1]*a1[1]*c0[1]*B[b,y,z]*D[d,r,w]
 if literal:
  for t,x,s,y,z,w,r in I.product(W,repeat=7):
   if x!=t or s!=t:continue
   for a,c,b,d,i,j in I.product(W,repeat=6):
    a0=A.get((x,a,y)); a1=A.get((s,c,r)); c0=C.get((t,z,w,i,j))
    b0=B.get((b,y,z)); d0=D.get((d,r,w))
    if a0 and a1 and c0 and b0 and d0:
     grouped.setdefault((b,d,a,c,i,j),Counter())[a0[0]+a1[0]+c0[0]]+=a0[1]*a1[1]*c0[1]*b0*d0
     words+=1
 for b,d,a,c,i,j in I.product(W,repeat=6):
  counts=grouped.get((b,d,a,c,i,j),Counter()) if literal else Counter()
  if not literal:
   for k,v in shift(b,d,a,c,i,j):counts[k]+=v;words+=1
  val={k:v%p for k,v in counts.items() if v%p}
  h=4*(p-1)
  assert all(k>=h for k in val)
  assert val.get(h,0)==int(b==d and a==i and c==j)
  for k in val:
   errors[k-h]+=1
   max_degree=max(max_degree,k)
  nz+=len(val)
 return dict(prime=p,physical_entries=p**6,literal_raw=literal, nonzero_coefficients=nz,
    highest_native_order=max_degree, relative_coeff_histogram=errors, monomial_placements=words)
if __name__=='__main__':
 assert all(check(p,True)['nonzero_coefficients']==check(p,False)['nonzero_coefficients'] for p in (2,3))
 print(json.dumps([check(p,p in (2,3)) for p in (2,3,5,7)],sort_keys=True))
