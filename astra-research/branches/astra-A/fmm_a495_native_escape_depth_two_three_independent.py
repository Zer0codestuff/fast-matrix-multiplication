"""Independent exact census of local two/three outside escapes using grade-short bridge candidates."""
from itertools import product,combinations
from functools import reduce
from operator import xor
from pathlib import Path
import argparse,json,collections

def rank(R):return len(eliminate(R))
def eliminate(R):
 B={}
 for x in R:
  x=normal(x,B)
  if x:B[(x&-x).bit_length()-1]=x
 return B

def normal(x,B):
 for i in sorted(B):
  if x>>i&1:x^=B[i]
 return x

def matrix(u,w):return sum(u<<(6*i)for i in range(6)if w>>i&1)
def span(B):
 H={0}
 for x in B:H|={x^y for y in H}
 return H

def target(Z):return [reduce(xor,(matrix(u,w)for u,v,w in Z if v>>j&1),0)for j in range(9)]

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--depth',type=int,choices=[2,3],required=True);a=p.parse_args();d=json.loads(a.source.read_bytes());T=[tuple(z)for z in d['cores'][3]['canonical_slots']];Y=T+[(40,0,63)];V=[x[1]for x in Y];D=[matrix(u,w)for u,v,w in Y];S=eliminate(D);assert len(S)==15 and reduce(xor,D)==0;C=target(T);A={matrix(u,w):(u,w)for u,w in product(range(1,64),repeat=2)};Q=collections.defaultdict(list);k=a.depth;
 for v in A:Q[normal(v,S)].append(v)
 assert len(Q[0])==16
 L=[]
 for grade,B in Q.items():
  if grade:
   for P in combinations(B,k):L.append((grade,P));
 R=[];W=[]
 for J in combinations(range(16),k+2):
  E=eliminate(V[j]^V[J[0]]for j in J);r=len(E)
  if r!=k:continue
  # For k=2,3 any smaller rank is impossible by cardinality of distinct omitted values.
  I=tuple(j for j in range(16)if j not in J);P0=[D[i]for i in I];B=eliminate(P0);assert len(B)==14-k;
  # All candidate matching is done with independent lowside normal forms of actual raw 36-bit matrices.
  MH={};
  for x in span(E.values())-{0}:
   b=(x&-x).bit_length()-1;P=[C[j]^(C[b]if x>>j&1 else 0)for j in range(9)if j!=b];B0=eliminate(normal(p,B)for p in P);assert len(B0)==k-1;H=frozenset(span(B0.values()));MH[x]=(H,P)
  stats={x:[0,0]for x in MH};
  for grade,P in L:
   dx=[normal(y^P[0],B)for y in P[1:]];H=frozenset(span(dx));
   for x,(H0,proj) in MH.items():
    if H!=H0:continue
    B1=eliminate(P0+list(P));assert len(B1)==14 and all(not normal(v,B1)for v in proj);missing={normal(v,B1)for v in C}-{0};assert len(missing)==1;old=missing.pop();stats[x][0]+=1
    for z in Q[0]+Q[grade]:
     if normal(z,B1)==old:
      assert rank(P0+list(P)+[z])==15 and rank(P0+list(P)+[z]+C)==15;stats[x][1]+=1;W.append(dict(omitted=J,x=x,retained_native=I,outside=[A[v]for v in P],bridge=A[z]));
  R.extend(dict(omitted=J,x=x,completed_14=c[0],finishing_dyads=c[1])for x,c in stats.items())
 print(k,'cards',len(R),'pure grade tuples',len(L),'fourteen covers',sum(x['completed_14']for x in R),'full exits',len(W),flush=True);
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),depth=k,rankone_count=len(A),native_count=len(Q[0]),same_grade_tuples=len(L),records=R,witnesses=W,scope='Actual low-pivot raw matrix quotient distinct from A494. For k=2,3 nonnative dyads must all share one nonzero WU grade: k+2 omitted distinct native labels have affine span ≥k, so covering its quotient by a line requires ≥k−1 independent combinations of the outside atoms returning to S. The outside grade rank is therefore exactly 1. A finishing single atom must be native or have that grade; otherwise it cannot enlarge the intersection with S. Complete for that depth only.'),f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()
