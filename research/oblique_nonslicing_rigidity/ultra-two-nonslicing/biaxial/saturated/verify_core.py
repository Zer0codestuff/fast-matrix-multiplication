"""Independent exact replay for the integer cores, both inverse directions."""
from itertools import product
from pathlib import Path
import hashlib,json
P=Path(__file__).parent
R=[]
for f in sorted(P.glob('core_*x*.json')):
 H=json.loads(f.read_text());m,p,a,c=H['core'];L=H['calls'];u,v=H['inflate'];N=m*p;K=L*a*c;assert K>=N;D=H['decoder'];assert len(D)==N and all(len(r)==K for r in D)
 B=[]
 for U,W in zip(H['X'],H['Y'],strict=True):
  assert (len(U),len(W))==(a,c);assert all(len(z)==m and set(z)<={-1,0,1}for z in U) and all(len(z)==p and set(z)<={-1,0,1}for z in W)
  for x,y in product(U,W):B.append([x[j]*y[i]for j,i in product(range(m),range(p))])
 count=0
 for i,j in product(range(N),repeat=2):assert sum(D[i][k]*B[k][j]for k in range(K))==int(i==j);count+=1
 if K==N:
  for i,j in product(range(K),repeat=2):assert sum(B[i][k]*D[k][j]for k in range(N))==int(i==j);count+=1
 R.append(dict(shape=[m*u,p*v],leaf_shape=[a*u,c*v],calls=L,integer_identities=count,sha256=hashlib.sha256(f.read_bytes()).hexdigest()))
print(json.dumps(R,indent=2))
