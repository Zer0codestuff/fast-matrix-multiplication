"""Independent raw 64-column exterior matrix proof for the decisive four-copy six-packet leaf."""
from itertools import product,combinations
from pathlib import Path
import argparse,collections,json

def bits(u):return [i for i in range(u.bit_length())if u>>i&1]
def xor(xs):
 a=0
 for x in xs:a^=x
 return a
def put(B,x):
 for p in sorted(B):
  if x>>p&1:x^=B[p]
 if not x:return False
 k=(x&-x).bit_length()-1;B[k]=x;return True
def span(X):
 B={}
 for x in X:put(B,x)
 return B
def rem(B,x):
 for k in sorted(B):
  if x>>k&1:x^=B[k]
 return x
def word(u,v):return sum(u<<(12*j)for j in bits(v))
def main():
 P=argparse.ArgumentParser();P.add_argument('out',type=Path);a=P.parse_args()
 L=[(2,5,1),(4,7,2),(1,14,4),(3,6,14),(7,15,10)]
 T=[(u<<(3*i),v,w<<(4*i))for i in range(4)for u,v,w in L]
 pairs=list(combinations(range(4),2));Z=[[0]*16 for _ in range(4)]
 for u,v,w in T:
  for i0 in range(4):
   for j in bits(v):
    if i0==j:continue
    for p in bits(w):Z[i0][p]^=u<<(12*pairs.index(tuple(sorted((i0,j)))))
 I=span(x for row in Z for x in row);assert len(I)==56
 target=[xor(word(u,v)for u,v,w in T if w>>i&1)for i in range(16)]
 assert len(span(target))==16
 G=collections.defaultdict(list);counts=collections.Counter()
 for v in range(1,16):
  M=[[rem(I, xor(1<<(p+12*pairs.index(tuple(sorted((i,j)))))for j in bits(v)if i!=j))for p in range(12)]for i in range(4)]
  C=[[0]*4 for _ in range(4096)]
  for u in range(1,1<<12):
   k=(u&-u).bit_length()-1;p=u&(u-1);m=[x^y[k]for x,y in zip(C[p],M)];C[u]=m
   N=set(m)-{0}
   if len(N)>1:continue
   g=next(iter(N))if N else 0;G[g].append(word(u,v))
 rmax=0
 for g in G:
  B=span(G[0]+([]if g==0 else G[g]));k=sum(not rem(B,x)for x in target)
  counts[len(B),k]+=1;rmax=max(k,rmax)
 assert len(G)==961 and rmax<16
 result=dict(raw_exterior_rank=len(I),global_UV_slice_rank=len(span(target)),exact_grade_lines_including_zero=len(G),true_candidate_dyads=sum(map(len,G.values())),profiles=[[*k,z]for k,z in sorted(counts.items())],most_contained_literal_target_slices=rmax,lower_leaf=20,lower_original=24,scope='Raw full global matrix; rank19 would give at most one exterior column-extension line. Enumerate all 4095 U masks and 15 collapsed output masks; none of the 961 possible line-grade pair dictionaries spans every target UV slice. This independently proves global leaf rank≥20 and certifies original six-packet rank24 after the four genuine support-loss charges.')
 with a.out.open('x')as fp:json.dump(result,fp,indent=2);fp.write('\n')
 print(result,flush=True)
if __name__=='__main__':main()
