from itertools import combinations
import json
def basis(x):
 p={}
 for a in x:
  while a:
   k=a.bit_length()-1
   if k in p:a^=p[k]
   else:p[k]=a;break
 return p
def red(a,p):
 for k in sorted(p,reverse=True):
  if a>>k&1:a^=p[k]
 return a
def dim(X):return len(basis(X))
def pm(a,b,n):
 z=0
 for i in range(4):
  if a>>i&1:z^=b<<(n*i)
 return z
def insum(xs):
 z=0
 for x in xs:z^=x
 return z
def lines(A):
 S=set(A)
 return [(a,b,a^b) for a,b in combinations(sorted(A),2) if b<a^b and a^b in S]
def run(extra):
 A=list(range(5,16))+( [extra] if extra else []);M={a:1<<i for i,a in enumerate(A)};N=len(A)
 forced=[M[1]^M[6],M[1]^M[7]] if extra==1 else []
 Z=lines(A)
 if extra==1:Z.remove((6,7,1)) if (6,7,1) in Z else Z.remove((1,6,7))
 act=[[M[a] for a in range(5,16) if (a&f).bit_count()%2]for f in range(1,16)]
 H={k:0 for k in ('total','Bdim','zero','active','extra','physical','high','pass')};proof=[]
 for L in combinations(Z,9):
  H['total']+=1
  P=basis([*forced,*(insum(M[a] for a in l) for l in L)])
  while True:
   B={a:red(x,P) for a,x in M.items()}
   if N-len(P)<5:H['Bdim']+=1;break
   if not all(B.values()):H['zero']+=1;break
   if any(dim(red(x,P) for x in X)<5 for X in act):H['active']+=1;break
   D=[];missing=False
   for a,b in combinations(A,2):
    if B[a]==B[b]:
     if a^b not in M:missing=True;break
     D.append(M[a]^M[a^b])
   if missing:H['extra']+=1;break
   P1=basis([*P.values(),*D])
   if len(P1)>len(P):P=P1;continue
   C=[pm(a,B[a],N) for a in range(5,16)]
   if dim(C)<11:H['physical']+=1;break
   C.extend(pm(a,B[b],N)for a,b,c in L)
   if dim(C)<20:H['high']+=1;break
   H['pass']+=1;proof.append({'extra':extra,'lines':L,'basis_B':dict(B),'formal_B_dimension':N-len(P)})
   break
 return H,proof
if __name__=='__main__':
 O={}
 for ext in (0,1,4):
  H,P=run(ext);O[ext]={'counts':H,'passes':P};print(ext,H)
 open('binary425-D449-eleven-strip-A-catalogues.json','w').write(json.dumps(O,separators=(',',':'))+'\n')
