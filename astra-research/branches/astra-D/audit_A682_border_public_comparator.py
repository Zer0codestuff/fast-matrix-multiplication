"""Public seed then exact DP tree. Costs are upper bounds, never mathematical minima."""
import itertools as I,json,hashlib
from pathlib import Path
C=14
P=Path('../../../.local/ref/renew/solven.json'); D=json.loads(P.read_text())
K=lambda t:tuple(sorted(t))
shapes=list(I.combinations_with_replacement(range(1,C+1),3))
R={x:[(x[0]*x[1]*x[2],('schoolbook',)),(10**8,('infinity',))]for x in shapes}
def record(x,b,q,rec):
 if q<R[x][b][0]: R[x][b]=(q,rec);return True
 return False
sc=0
for s in D['schemes']:
 x=K(s['format'])
 if x[-1]<=C and 'Q' in s['fields'] and s.get('verified'):
  sc+=1;record(x,0,s['rank'],('exact seed',s['source'],s['file'],s.get('source_scheme_url')))
m13='https://doi.org/10.7868/S0044466913120168'
m15='https://doi.org/10.7868/S0044466915040171'
border=[
 ((2,2,3),10,'Bini–Lotti–Romani; equality proof by Conner–Harper–Landsberg', 'https://doi.org/10.1017/fmp.2022.20'),
 ((2,2,4),13,'Smirnov cited by Conner–Harper–Landsberg','https://arxiv.org/abs/1911.07981'),
 ((2,2,5),16,'Smirnov, cited by Conner–Harper–Landsberg','https://arxiv.org/abs/1911.07981'),
 ((2,2,6),19,'Smirnov cited by Conner–Harper–Landsberg','https://arxiv.org/abs/1911.07981'),
 ((2,2,7),22,'Smirnov, 2015',m15),
 ((2,3,3),14,'Smirnov, 2013, Table 4',m13),
 ((2,4,4),24,'Smirnov, On the Approximate Bilinear Algorithms for Multiplication of N x N and N x 2 Matrices','https://www.researchgate.net/publication/308992223_On_the_Approximate_Bilinear_Algorithms_for_Multiplication_of_N_x_N_and_N_x_2_Matrices'),
 ((2,5,5),37,'Smirnov, ibid.','https://www.researchgate.net/publication/308992223_On_the_Approximate_Bilinear_Algorithms_for_Multiplication_of_N_x_N_and_N_x_2_Matrices'),
 ((3,3,3),20,'Smirnov, 2013',m13),
 ((3,3,4),27,'Smirnov, An Approximate Bilinear Algorithm of Length 27','https://www.researchgate.net/publication/299599750_An_Approximate_Bilinear_Algorithm_of_Length_27_for_Multiplication_of_3_x_3_and_3_x_4_Matrices'),
 ((4,4,4),46,'Smirnov, 2014','https://arxiv.org/abs/1412.1687'),
 ((5,5,5),89,'Sedoglavic-Smirnov 2021','https://arxiv.org/abs/2101.12568')]
for x,q,n,u in border:record(x,1,q,('approx seed',n,u))
P0=[]
for x in shapes:
 for i in range(3):
  for m in range(1,1+x[i]//2):
   a=K(x[:i]+(m,)+x[i+1:]);b=K(x[:i]+(x[i]-m,)+x[i+1:])
   P0.append((x,a,b,'split',i,m))
P1=[]
for a,b in I.combinations_with_replacement(shapes,2):
 if a==(1,1,1) or b==(1,1,1) or a[-1]*b[0]>C or a[0]*b[-1]>C:continue
 for bp in sorted(set(I.permutations(b))):
  x=K(tuple(x*y for x,y in zip(a,bp)))
  if max(x)<=C and x not in (a,b):P1.append((x,a,b,'product',bp))
Pads=[]
for a in shapes:
 for i in range(3):
  if a[i]>1: Pads.append((K(a[:i]+(a[i]-1,)+a[i+1:]),a,i))
rm=1
while rm:
 rm=0
 for x,a,i in Pads:
  for t in (0,1):
   q=R[a][t][0]
   if q<10**8: rm+=record(x,t,q,('pad',a,t,i))
 for x,a,b,tag,*aux in P0+P1:
  for u,v in I.product((0,1),repeat=2):
   ra,rb=R[a][u][0],R[b][v][0]
   if max(ra,rb)>=10**8:continue
   rm+=record(x,u|v,ra+rb if tag=='split' else ra*rb,(tag,a,b,u,v,*aux))
 print('UPDATES',rm,flush=True)
def tree(x,b):
 q,s=R[x][b];tag=s[0]
 if tag=='pad':
  _,a,t,i=s;sub=[tree(a,t)]
 elif tag in ('split','product'):
  _,a,a2,u,v,*_=s;sub=[tree(a,u),tree(a2,v)]
 else:sub=[]
 out=dict(shape=x,approx=bool(b),cost=q,recipe=s)
 if sub:out['children']=sub
 return out
out=dict(public_catalog_sha=hashlib.sha256(P.read_bytes()).hexdigest(),public_seed_count=sc,approx_seed=border,max_dimension=C,operations=['split one physical dimension','pad / restrict axis','rectangular Kronecker'],recipes=[tree((7,7,9),b)for b in (0,1)])
print(json.dumps(out['recipes'],indent=2))
Path('audit_A682_border_public_comparator.json').write_text(json.dumps(out,indent=2)+'\n')
