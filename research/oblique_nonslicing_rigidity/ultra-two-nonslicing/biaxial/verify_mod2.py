"""Independent Python bitset check; modulo two full column rank proves a rational decoder."""
from pathlib import Path
import hashlib,json
P=Path(__file__).parent
def cert(name,m,p,a,c,L):
 f=P/name;J=json.loads(f.read_text());M,N,A,C=J['core'];u,v=J['inflate'];assert (M*u,N*v,A*u,C*v)==(m,p,a,c);assert len(J['calls'])==L
 piv={};count=0
 for X,Y in J['calls']:
  assert (len(X),len(Y))==(A,C);assert all(len(z)==M and set(z)<={0,1} for z in X) and all(len(z)==N and set(z)<={0,1} for z in Y)
  for x in X:
   for y in Y:
    h=sum(1<<(i*N+j)for i,u in enumerate(x)for j,v in enumerate(y)if u and v);count+=1
    while h:
     top=h.bit_length()-1
     if top not in piv:piv[top]=h;break
     h^=piv[top]
 assert len(piv)==M*N==J['rank'];assert L*a<m*((p+c-1)//c) and L*c<p*((m+a-1)//a)
 return dict(external=[m,p],inner=[a,c],calls=L,mod2_checks=[count,M*N],composition_only=True,sha256=hashlib.sha256(f.read_bytes()).hexdigest())
print(json.dumps([cert('mod2_38x92.json',38,92,26,27,5),cert('mod2_59x47.json',59,47,26,27,4)],indent=2))
