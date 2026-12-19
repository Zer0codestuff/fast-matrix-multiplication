"""Independent polynomial multiplication of all characteristic-three contextual calls."""
from pathlib import Path
from itertools import product
import hashlib,json,sys
P=Path(__file__).parent

def poly(x,y,p):
 c=[0]*(len(x)+len(y)-1)
 for i,u in enumerate(x):
  for j,v in enumerate(y):c[i+j]=(c[i+j]+u*v)%p
 return c

def build():
 J=json.loads((P/'prime3.json').read_text());A=json.loads((P/'atlas.json').read_text())[0];S=json.loads((P/'tangent44.json').read_text())[0];assert S['prime']==3 and S['success'];m=J['m'];n=J['n'];p=3
 piv={}
 for x in A['subgroup_generators']:
  while x:
   h=x&-x
   if h in piv:x^=piv[h]
   else:piv[h]=x;break
 def red(x):
  for h in sorted(piv):
   if h&x:x^=piv[h]
  return x
 C=A['binary_columns'];cosets=list(map(red,S['orbit_representatives']));assert set(cosets)==set(map(red,C));W={};G={}
 for i,j,z in S['solution']:
  if i=='y':G[j]=z
  else:W[i,j]=z
 masks=[sum(1<<j for j,t in enumerate(u)if t<0)for u in J['rays']];index={u:i for i,u in enumerate(masks)};B=[set(masks[i]for i in L)for L in J['contexts']]
 gam={}
 for k,U in enumerate(B):
  a=min(U);hyp=[]
  for x in C:
   t=x^a
   if {t^y for y in C}==U:hyp.append(t)
  assert len(hyp)==1
  g=hyp[0];assert red(g)==0
  for l,x in enumerate(C):gam[index[x^g],k]=G.get(l,0)
 coef=[[[0]*4 for _ in range(m*m)]for _ in range(n)];calls=[]
 for rid,ks in J['calls_by_ray_and_context']:
  assert len(ks)==3;u=J['rays'][rid];q=cosets.index(red(masks[rid]));w=[[v%p,(v*W.get((q,i),0))%p]for i,v in enumerate(u)]
  calls.append(dict(row_factor=w,output_factor=w,contracted_diagonal=[[k,1,gam[rid,k]]for k in ks],scalar='1/t'))
  for k in ks:
   y=[1,gam[rid,k]]
   for i,j in product(range(m),repeat=2):
    z=poly(poly(w[i],w[j],p),y,p);a=coef[k][i*m+j]
    for r in range(4):a[r]=(a[r]+z[r])%p
 count=[0]*4
 for C0 in coef:
  for i,q in enumerate(C0):
   assert q[0]==0 and q[1]==int(i//m==i%m)
   for j in range(4):count[j]+=bool(q[j])
 G0=dict(shape=[m,n,1],calls=len(calls),call_shape=[1,3,1],laurent_exponents=[-1,0,1,2],diagonal_scalar_coefficients_checked=n*m*m*4,off_diagonal_coefficients_identically_zero=n*(n-1)*m*m*4,nonzero_coefficients_by_exponent=count,tangent_receipt_sha256=hashlib.sha256((P/'tangent44.json').read_bytes()).hexdigest())
 return G0,calls
if __name__=='__main__':
 out,calls=build();print(json.dumps(out,indent=2));
 if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(calls,separators=(',',':'))+'\n')
