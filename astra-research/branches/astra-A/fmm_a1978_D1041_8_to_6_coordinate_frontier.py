"""Exact coordinate truncations 8^3 -> 6^3 of D1041 integral witness.
No candidate below known cap assumed. Test formula by full Brent."""
import itertools as it,json,collections as co,hashlib
from pathlib import Path
from flint import fmpz_mat as M

def load():
 P=Path('../astra-D/verify-D1041-DPS48-all-ring-rank336.json')
 text=P.read_bytes();assert hashlib.sha256(text).hexdigest()=='cc080bcd0cf61be9b7501c0a78fd3799750678373cd397e2260476341f6982b2'
 return json.loads(text)['term_factors']
def brent(F,n):
 d=n*n;D=[0]*(d*d*d)
 for X in F:
  A,B,C=[[(i,x)for i,x in enumerate(v)if x]for v in X]
  assert all((A,B,C))
  for (i,u),(j,v)in it.product(A,B):
   for k,w in C:D[(i*d+j)*d+k]+=u*v*w
 bad=0
 for a,b,c in it.product(range(d),repeat=3):
  i,j=divmod(a,n);k,l=divmod(b,n)
  bad+=int(D[(a*d+b)*d+c]!=int(j==k and c==i*n+l))
 assert not bad
 return d**3

def main():
 K=list(it.combinations(range(8),6));F=load()
 M0=[[[0]*len(K)for _ in K]for h in range(3)]
 maxrk=[co.Counter(M([x[j:j+8]for j in range(0,64,8)]).rank()for T in F for x in [T[h]])for h in range(3)]
 support=[[sum(1<<j for j,z in enumerate(x)if z)for x in t]for t in F]
 rmask=[[sum(1<<(8*a+b)for a in J for b in T)for T in K]for J in K]
 for q,h in it.product(range(len(F)),range(3)):
  v=support[q][h]
  for j,k in it.product(range(len(K)),repeat=2):
   if v&rmask[j][k]:M0[h][j][k]|=1<<q
 E=co.Counter();best=999;W=[]
 for a,b,c in it.product(range(len(K)),repeat=3):
  p=M0[0][a][b]&M0[1][b][c]&M0[2][a][c]
  r=p.bit_count();E[r]+=1
  if r<best:best=r;W=[]
  if r==best:W.append((a,b,c,p))
 a,b,c,p=W[0];U=K[a];V=K[b];W0=K[c]
 T=[[ [F[i][h][8*x+y]for x in J for y in L]for h,(J,L)in enumerate(((U,V),(V,W0),(U,W0)))]for i in range(len(F))if(p>>i)&1]
 R=dict(total=len(K)**3,best=best,minimums=len(W),chosen=[U,V,W0],tested=brent(T,6),matrix_rank_hist=maxrk,
        histogram=sorted(E.items()),terms=T)
 print({k:v for k,v in R.items()if k not in ('terms','histogram')},flush=True)
 with open('FMM-A1978-D1041-coordinate-6-census-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
