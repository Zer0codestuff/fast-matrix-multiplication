"""Subgroup-equivariant first-order Laurent lift with the shrunken Paley contexts."""
from pathlib import Path
from itertools import product
import json,sys
P=Path(__file__).parent

def reduct(x,B):
 y=x
 for a in sorted(B,reverse=True):
  if y>>(a.bit_length()-1)&1:y^=a
 return y

def solve(row):
 m,p=row['hadamard_order'],row['prime'];C=row['binary_columns'];B=row['subgroup_generators'];classes=sorted(set(reduct(u,B)for u in C));groups=[classes.index(reduct(u,B))for u in C];J=[[1-2*(u>>i&1)for i in range(m)] for u in C]
 masks=[[sum(J[r][i]*J[r][j]for r in range(m)if groups[r]==c)%p for i,j in product(range(m),repeat=2)]for c in range(len(classes))]
 basis=[];labels=[]
 for g,M in enumerate(masks):
  for i in range(m):
   basis.append({s:val for s,val in enumerate(M) if val and (s//m==i or s%m==i)}); # symmetric outside deformation, diagonal requires factor two
   if i*m+i in basis[-1]:basis[-1][i*m+i]=(2*basis[-1][i*m+i])%p
   labels.append([g,i])
 for a,u in enumerate(J):
  basis.append({i*m+j:(u[i]*u[j])%p for i,j in product(range(m),repeat=2)});labels.append(['y',a])
 Q={};W={}
 def sub(x,y,a):
  for j,b in y.items():
   k=(x.get(j,0)-a*b)%p
   if k:x[j]=k
   else:x.pop(j,None)
 for e,z in enumerate(basis):
  x=z.copy();v={e:1}
  while x:
   i=min(x);a=x[i]
   if i in Q:sub(x,Q[i],a);sub(v,W[i],a)
   else:
    a=pow(a,-1,p);Q[i]={j:b*a%p for j,b in x.items()};W[i]={j:b*a%p for j,b in v.items()};break
 x={i*(m+1):1 for i in range(m)};v={}
 while x:
  i=min(x)
  if i not in Q:break
  a=x[i];sub(x,Q[i],a);sub(v,W[i],-a)
 return dict(prime=p,ambient=m,ray_orbits=len(classes),orbit_representatives=classes,variables=len(basis),rank=len(Q),success=not x,target_residual=len(x),solution=sorted([*labels[i],a]for i,a in v.items()if labels[i][0]!='y')+sorted([*labels[i],a]for i,a in v.items()if labels[i][0]=='y') if not x else [])
if __name__=='__main__':
 T=json.loads((P/'atlas.json').read_text());print(json.dumps([solve(row)for row in T if row['hadamard_order']<=int(sys.argv[1])],indent=2))
