"""Solve the complete first-order fixed-leading D4 Laurent ansatz over F2."""
from pathlib import Path
from itertools import product
import json
P=Path(__file__).parent

def idx(h,k,i,j):return ((h*4+k)*9+i)*9+j

def mat(U,V,Y):
 return sum(1<<idx(h,k,i,j) for h,k in product(range(4),repeat=2)for i,j in Y if U[h]&1 and V[k]&1)

def check():
 J=json.loads((P/'context_certificate.json').read_text());D=json.loads((P/'d4_certificate.json').read_text());tag=[];cols=[];leading=fixed=0
 for edge,((v,u,w),Q) in enumerate(zip(D['factors'],J['contexts'],strict=True)):
  ys=[(i,i)for i in Q]
  if w%2==0:
   if (w//2)%2:fixed^=mat(u,v,ys)
   continue
  leading^=mat(u,v,ys)
  for i in range(4):
   t=[int(j==i)for j in range(4)];cols.extend([mat(t,v,ys),mat(u,t,ys)]);tag.extend([[edge,'u',i],[edge,'v',i]])
  # Complete tangent space to the rank-two contracted matrix at diag(Q).
  for i,j in product(range(9),repeat=2):
   if i in Q or j in Q:cols.append(mat(u,v,[(i,j)]));tag.append([edge,'y',i,j])
 assert leading==0
 tar=mat([1]*4,[1]*4,[]) # construct identity on reshuffle coordinates only
 tar=sum(1<<idx(h,h,i,i)for h in range(4)for i in range(9))^fixed
 B={}
 for i,x in enumerate(cols):
  y=1<<i
  while x:
   r=x.bit_length()-1
   if r not in B:B[r]=(x,y);break
   z,w=B[r];x^=z;y^=w
 x,y=tar,0
 while x:
  r=x.bit_length()-1
  if r not in B:break
  z,w=B[r];x^=z;y^=w
 # Decode an independent inconsistency functional by low-to-high back-substitution.
 out=dict(parameters=len(cols),tangent_rank=len(B),nonzero_target_residual=x.bit_count(),first_order_exists=not x)
 if x:
  r=x.bit_length()-1;ell=1<<r
  for j,(z,_) in sorted(B.items()):
   if (z&ell).bit_count()%2:ell^=1<<j
  assert all((z&ell).bit_count()%2==0 for z in cols) and (tar&ell).bit_count()%2==1
  out['inconsistency_dual']=[i for i in range(1296)if ell>>i&1]
 else:out['parameters_used']=[tag[i]for i in range(len(tag))if y>>i&1]
 return out
if __name__=='__main__':print(json.dumps(check(),indent=2))
