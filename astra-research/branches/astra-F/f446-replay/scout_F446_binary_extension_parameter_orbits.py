"""Generate concise native tensors at every available GF(4) D1069 scalar triple."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-D'
S=(P/'verify-D1069-DPS48-independent-vertex-integral-laurent.json').read_bytes()
assert sha256(S).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(S)['slot_factors']
Z=(P/'verify-D961-DPS48-universal-binary-residual.json').read_bytes()
assert sha256(Z).hexdigest()=='4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d'
K=json.loads(Z)
P4=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
def qmul(*x):
 u=1
 for m in x:u=P4[u][m]
 return u
def qxor(x):
 v=0
 for u in x:v^=u
 return v
def pw(x,n):
 assert not n<0 or x
 if n<0:x=P4[x][x];n=-n
 return qmul(*[x]*n)
def value(q,t):
 e,M=q
 return qmul(qmul(*(pw(x,-n)for x,n in zip(t,e))),
             qxor(qmul(*(pw(t[2*i],n)for i,n in enumerate(g)))for g,c in M if c%2))
def rank(us):
 R={};J=[]
 for k,u in enumerate(us):
  u=list(u)
  for j in range(len(u)):
   v=u[j]
   if not v:continue
   if j in R:u=[x^P4[v][y]for x,y in zip(u,R[j])]
   else:R[j]=[P4[v][P4[v][x]]for x in u];J.append(k);break
 return J
def concise(M):
 axes=[]
 for a in range(3):
  C=[[]for i in range(16)]
  for z,u in zip(product(range(16),repeat=3),M):C[z[a]].append(u)
  axes.append(rank(C))
 return axes,[M[256*i+16*j+k]for i,j,k in product(*axes)]
T=[0]*4096
for j,v in K['full_integral_nonzero_residual']:T[j]=v%2
Y=[dict(params='D961',T=concise(T))]
for x,y,z in product((2,3),(1,2,3),(2,3)):
 t=(x,x^1,y,y^1,z,z^1)
 M=[[[value(a,t)for a in l]for l in q]for q in D]
 X=list(product(range(16),repeat=3))
 H={(4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3)}
 def coeff(S):return [qxor(qmul(s[0][i],s[1][j],s[2][k])for s in S)for i,j,k in X]
 R=coeff(M[32:])
 F=coeff(M[:32])
 assert all(a^b==int(z in H)for a,b,z in zip(R,F,X))
 A,C=concise(R)
 Y.append(dict(params=(x,y,z),T=(A,C)))
 print((x,y,z),list(map(len,A)),sum(bool(v)for v in R),flush=True)
(p/'scout_F446_binary_extension_parameter_orbits.json').write_text(json.dumps(Y,separators=(',',':'))+'\n')
with (p/'F446_concise_Gf4.in').open('w')as f:
 print(len(Y),file=f)
 for item in Y:
  A,B=item['T']
  print(*map(len,A),file=f)
  print(*B,file=f)
