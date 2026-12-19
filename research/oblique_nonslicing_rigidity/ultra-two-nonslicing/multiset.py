"""Enumerate necessary shape multisets using exact quotient dimensions and finite budgets."""
from flags import *
def subsets(t,B,T):
 P=[(p,fee(p),prod(p)) for p in product(*(range(1,d+1) for d in t)) if p!=t];fin=set();counts=[]
 for q,r,v in P:
  if r*T>v*B or r>B:continue
  S=sorted(set(tuple(q[i] if z[i] else t[i] for i in range(3)) for z in product([0,1],repeat=3))-{t},key=prod)
  dims=list(map(prod,S));C=[]
  for p,k,w in P:
   if k*v<r*w or k>B-r:continue
   gs=tuple(w-prod(max(0,a+c-e) for a,c,e in zip(p,s,t)) for s in S); C.append((p,k,gs))
  n=B-r
  while C:
   cnt=len(C)
   for j,d in enumerate(dims):
    if d>=T:continue
    dp=maxgain(C,j,n)
    if d+dp[n]<T:C=[];break
    C=[coin for coin in C if d+coin[2][j]+dp[n-coin[1]]>=T];
   if len(C)==cnt:break
  if not C:continue
  C.sort(key=lambda c:(-c[1],c[0]));nn=len(C);D=[[maxgain(C[i:],j,n) for j in range(len(S))] for i in range(nn+1)];
  def walk(i,b,got,chosen):
   if any(got[j]+D[i][j][b]<T for j in range(len(S))):return
   if i==nn:
    fin.add(tuple(sorted((q,)+chosen)));return
   p,k,gs=C[i]
   for m in range(1+b//k):walk(i+1,b-m*k,tuple(z+m*g for z,g in zip(got,gs)),chosen+(p,)*m)
  walk(0,n,dims,());counts.append((q,len(C)))
 return fin

def mixedcap(t,blocks):
 # Candidate superspace: along each axis choose full space or the actual image of any block.
 n=len(blocks);best=sum(map(prod,blocks));bi=None
 for ix in product(range(-1,n),repeat=3):
  s=tuple(t[j] if a<0 else blocks[a][j] for j,a in enumerate(ix));h=prod(s)
  for l,p in enumerate(blocks):h+=prod(p)-prod(p[j] if ix[j] in (-1,l) else max(0,p[j]+s[j]-t[j]) for j in range(3))
  if h<best:best=h;bi=ix
 return best,bi
if __name__=='__main__':
 t=(7,7,9);out=[]
 for b in range(313,320):
  target=b+119;f=subsets(t,b,target);f1=sorted((x,k) for k in f if (x:=mixedcap(t,k)[0])>=target);out.append(dict(budget=b,required=target,count=len(f),surviving=f1));print(b,target,len(f),len(f1),flush=True)
 (Path(__file__).parent/'multiset.json').write_text(json.dumps(out,indent=2)+'\n')
