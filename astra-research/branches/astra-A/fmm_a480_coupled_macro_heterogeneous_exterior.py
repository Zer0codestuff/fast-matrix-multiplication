"""Exterior rank on full four-block macro with nonidentical projections, a stronger test than repeated local flags."""
from pathlib import Path
from itertools import permutations,combinations
from functools import reduce
from operator import xor
import argparse,json,math,random,collections
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix,koszul,wedge
from fmm_a478_coupled_macro_substitution_closure import compact

def key0(Z):
 return tuple(tuple(sorted(i.bit_count()for i in range(1,1<<len(z))if not reduce(xor,(z[j]for j in ix(i)),0)))for z in Z)

def dep(Z):return tuple(tuple(i for i in range(1,1<<len(z))if not reduce(xor,(z[j]for j in ix(i)),0))for z in Z)

def isom(P,Q,n):
 F=lambda v,J:sum(1<<J[j]for j in ix(v))
 R=[tuple(sorted(set(F(a,range(n))for a in x)))for x in Q];S=[set(a)for a in R];
 L=[tuple(sum(1 for m in P[i]if m>>j&1 and m.bit_count()==k)for i in range(3)for k in range(1,n+1))for j in range(n)];M=[tuple(sum(1 for m in Q[i]if m>>j&1 and m.bit_count()==k)for i in range(3)for k in range(1,n+1))for j in range(n)];C=[tuple(j for j in range(n)if M[j]==L[i])for i in range(n)];
 a=[-1]*n;H=sorted(range(n),key=lambda j:len(C[j]));
 def dfs(i,z):
  if i==n:return all(all(F(b,a)in S[j]for b in P[j])for j in range(3))
  j=H[i]
  for w in C[j]:
   if z>>w&1:continue
   a[j]=w
   if dfs(i+1,z|1<<w):return True
  a[j]=-1
  return False
 return tuple(a)if dfs(0,0)else None

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--size',type=int,default=7);p.add_argument('--trials',type=int,default=30);a=p.parse_args();d=json.loads(a.source.read_bytes());T=json.loads(Path(d['source']).read_bytes())['cores'][3]['canonical_slots'];R={};H=[];F=[];rr=random.Random(480);
 for I,K,E in d['records']:
  if len(I)!=a.size or E[0]>=4*len(I):continue
  Z=tuple(tuple(T[j][i]for j in I)for i in range(3));P=dep(Z);q=key0(Z);L=R.setdefault(q,[]);fr=None
  for j in L:
   X=H[j];perm=isom(P,X['dep'],len(I));
   if perm is not None:fr=[j,perm];break
  if fr is not None:H[fr[0]]['members'].append([I,fr[1]]);continue
  L.append(len(H));H.append(dict(rep=I,dep=P,modal=K,previous=E[0],members=[[I,list(range(len(I)))]]));
 for G in H:
  I=G['rep'];C=[compact([T[j][i]for j in I])for i in range(3)];D=[x[0]for x in C];Z=[x[1]for x in C];M=[(u<<(D[0]*i),v<<(D[1]*i)if i<3 else v|(v<<D[1])|(v<<(2*D[1])),w<<(D[2]*i))for i in range(4)for u,v,w in zip(*Z)];d0=[D[0]*4,D[1]*3,D[2]*4];X=list(zip(*M));best=G['previous'];cert=None
  for c,p0 in [(3,1),(4,1),(4,2),(5,2),(6,2),(6,3),(7,3)]:
   for k in (0,2,1):
    ax=[i for i in range(3)if i!=k];u,w=[X[i]for i in ax];a0,b0=[d0[i]for i in ax];den=math.comb(c-1,p0)
    if min(math.comb(c,p0)*a0,math.comb(c,p0+1)*b0)<=((4*len(I)-1)*den):continue
    for s in range(a.trials):
     A=[rr.getrandbits(d0[k])for _ in range(c)];
     if rank(A)!=c:continue
     V=[sum(((x&t).bit_count()%2)<<j for j,t in enumerate(A))for x in X[k]];r=koszul(u,V,w,a0,c,b0,p0);wt=(r+den-1)//den
     if wt>best:best=wt;cert=dict(axis=k,compressed=c,exterior=p0,matrix_rank=r,projection=A,scale=den);assert best<=4*len(I)
     if best==4*len(I):break
    if best==4*len(I):break
   if best==4*len(I):break
  G.update(bound=best,certificate=cert);print('class',I,'multiplicity',len(G['members']),'bound',best,flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),size=a.size,classes=H,closed=sum(len(x['members'])for x in H if x['bound']==4*a.size),scope='Exact binary Koszul witnesses using unequal projection on private blocks, with exact component isomorphism by simultaneous term-permutation matching of all three binary factor relation spaces. Unsuccessful trial counts do not give upper bounds.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
