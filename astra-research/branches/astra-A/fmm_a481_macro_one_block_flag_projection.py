"""One-block slice substitution, preserving a heterogeneous macro Koszul rank if possible."""
from pathlib import Path
from itertools import combinations
from functools import reduce
from operator import xor
import argparse,json,math,random,collections
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix,koszul,wedge,grasm,col
from fmm_a478_coupled_macro_substitution_closure import compact,flat

def kspaces(d,c):
 for I in combinations(range(d),c):
  J=[j for j in range(d)if j not in I];A=[(i,j)for i,x in enumerate(I)for j in J if j<x]
  for z in range(1<<len(A)):
   Z=[1<<i for i in I]
   for e in ix(z):i,j=A[e];Z[i]^=1<<j
   yield tuple(Z)

def change(x,D):
 for b in sorted(D,reverse=True):
  if x>>(b.bit_length()-1)&1:x^=b
 return x

def makemacro(T,rep):
 C=[compact([T[j][i]for j in rep])for i in range(3)];D=[x[0]for x in C];Z=[x[1]for x in C];M=[(u<<(D[0]*i),v<<(D[1]*i)if i<3 else v|(v<<D[1])|(v<<(2*D[1])),w<<(D[2]*i))for i in range(4)for u,v,w in zip(*Z)];return D,Z,M

def val(F,M,D):
 z=F['axis'];p=F['exterior'];c=F['compressed'];ax=[i for i in range(3)if i!=z];X=list(zip(*M));return koszul(X[ax[0]],col(X[z],F['projection']),X[ax[1]],D[ax[0]],c,D[ax[1]],p)

def find(CT,T,a,rr):
 I=CT['rep'];d,Z,M=makemacro(T,I);D=[4*d[0],3*d[1],4*d[2]];best=CT['bound'];L=[];base=flat(Z,d);n=len(I);Q={};work=0;cert=None
 # Fourth-block restrictions suffice as D4 permits full block permutation over F2; no need to test first 3 separately.
 for i in (0,2):
  j=2-i
  for e in range(1,min(3,d[i])):
   for P in kspaces(d[i],e):
    Y=Z.copy();Y[i]=[change(x,P)for x in Z[i]];g=base[j]-flat(Y,d)[j]
    if g<=0:continue
    # Kernel in block 3; use the full projected tensor, not a renormalized local surrogate.
    D1=[p<<(3*d[i])for p in P];X=[tuple(change(x,D1)if t==i else x for t,x in enumerate(z))for z in M];
    L.append((g,i,P,X))
 L.sort(key=lambda x:(-x[0],x[1],len(x[2]),x[2]));flags=[]
 F=CT['certificate'];
 if F is not None:flags.append(F)
 for c,p in ((3,1),(4,1),(4,2),(5,2),(6,2),(6,3),(7,3)):
  ds=math.comb(c-1,p)
  for z in range(3):
   x,y=[i for i in range(3)if i!=z];
   if min(math.comb(c,p)*D[x],math.comb(c,p+1)*D[y])<=((4*n-4)*ds):continue
   for t in range(a.trials):
    A=[rr.getrandbits(D[z])for _ in range(c)];
    if rank(A)==c:flags.append(dict(axis=z,exterior=p,compressed=c,projection=A,scale=ds))
 for F in flags:
  n0=val(F,M,D);d0=F['scale'];upper=(n0+d0-1)//d0
  if not L or upper+L[0][0]<=best:continue
  # Alternation between high gain and low quotient loss is exact per returned certificate.
  for g,i,P,X in L:
   if upper+g<=best:break
   work+=1;r=val(F,X,D);v=g+(r+d0-1)//d0
   if v>best:best=v;cert=dict(gain=g,killed_block=3,kernel_axis=i,kernel=P,diminished_axis=2-i,flag=F,flag_rank=r,unprojected_flag_rank=n0);assert best<=4*n
   if best==4*n:break
  if best==4*n:break
 return dict(rep=I,members=CT['members'],prior=CT['bound'],bound=best,certificate=cert,usable_flags=len(flags),usable_kernels=len(L),combinations_tested=work)

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--trials',type=int,default=10);a=p.parse_args();d=json.loads(a.source.read_bytes());T=json.loads(Path(json.loads(Path(d['source']).read_bytes())['source']).read_bytes())['cores'][3]['canonical_slots'];rr=random.Random(481);R=[]
 for C in d['classes']:
  if C['bound']>=4*d['size']:continue
  r=find(C,T,a,rr);R.append(r);print(r['rep'],r['prior'],r['bound'],r['usable_kernels'],r['combinations_tested'],flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),size=d['size'],results=R,scope='Certified lower bound from exact loss of opposite private modal rank in one block plus an exterior flattening of the whole projected macro. Projections are tried but certificates do not rely on randomness. Remaining open are not classified.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
