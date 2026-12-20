"""Use tight output span constraints on already enumerated stock MM charts (local)."""
from pathlib import Path
import collections,itertools,json
D=json.load(open('binary425-D108-input-bits.json'))['pool']
def bits(x):
 while x:
  y=x&-x;yield y.bit_length()-1;x^=y
def xor(xs):
 z=0
 for x in xs:z^=x
 return z
def ins(R,t):
 while t:
  i=t.bit_length()-1
  if i not in R:R[i]=t;return True
  t^=R[i]
 return False
def spaces(n):
 W={frozenset({0})};R=[]
 for d in range(1,n+1):
  W={frozenset(S|{x^z for z in S}) for S in W for x in range(1,1<<n) if x not in S};E=[]
  for S in W:
   T={};p=[]
   for s in sorted(S):
    if ins(T,s):p.append(s)
   E.append(p)
  R.extend(E)
 return R
def projectA(a,U):
 return sum(((a&sum(1<<(2*i+k) for i in bits(u))).bit_count()&1)<<(2*j+k)for j,u in enumerate(U)for k in range(2))
def projectB(b,V):
 return sum((((b>>(5*k))&v).bit_count()&1)<<(len(V)*k+j)for j,v in enumerate(V)for k in range(2))
A=spaces(4);B=spaces(5)
for i in range(2):
 R=[sum(b<<(10*j)for j in bits(a))for a,b,w in D[i]['terms']]
 F=Path(f'binary425-D115-extension-seed{i}.txt').read_text().splitlines();_,m,_=map(int,F[0].split());Z=[int(z.split()[0])for z in F[21:21+m]]
 C=[]
 for x in Z:
  T=xor(R[k]for k in bits(x));a=sum(1<<j for j in range(8)if T>>(10*j)&1023);b=T>>(10*next(bits(a)))&1023
  assert sum(b<<(10*j)for j in bits(a))==T;C.append((a,b,T))
 FF=Path(f'binary425-D383-quota2-eight-seed{i}.log').read_text().splitlines();hist=collections.Counter();ok=[];cert=[]
 PAD={a:[projectA(a,U)for U in A]for a,b,t in C};PBD={b:[projectB(b,V)for V in B]for a,b,t in C}
 for h in FF:
  if not h.startswith('HIT '):continue
  f,g,j,mask,r,d=map(int,h.split()[1:]);
  if r!=24:continue
  E={};K=[]
  for k in bits(mask):
   if ins(E,C[k][2]):K.append(C[k])
  assert len(K)==24
  kill=None
  for l,U in enumerate(A):
   n=len(U); aa=[PAD[a][l]for a,b,t in K]
   for v,V0 in enumerate(B):
    m=len(V0)
    if n*m+8-max(2*n,2*m)>=d:continue
    A0={};B0={};bb=[PBD[b][v]for a,b,t in K]
    for a,b in zip(aa,bb):
     if a and b:ins(A0,a);ins(B0,b)
    fl=max(2*n-len(A0),2*m-len(B0)); cap=n*m+8-fl
    if cap<d:
     kill=(U,V0,len(A0),len(B0),cap);break
   if kill:break
  if not kill:ok.append(h);hist['remaining']+=1
  else:hist['excluded']+=1;cert.append({'H':h,'tight':kill})
 print(i,dict(hist));Path(f'binary425-D400-quota2-eight-stock-seed{i}-remaining.log').write_text('\n'.join(ok)+'\n');Path(f'binary425-D400-quota2-eight-stock-seed{i}-cert.json').write_text(json.dumps(cert,indent=2)+'\n')
