"""Exact binary residual quotient contacts with the entire macro modal subspace and its signed mixed seeds."""
from pathlib import Path
from itertools import combinations
import argparse,json,collections
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add

def rem(x,B):
 for i in sorted(B):
  if x>>i&1:x^=B[i][0]
 return x

def make(X):
 B={}
 for x in X:add(B,x,0)
 return B

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('seams',type=Path);p.add_argument('out',type=Path);a=p.parse_args();d=json.loads(a.source.read_bytes());seam=json.loads(a.seams.read_bytes());T=list(next(iter(read(Path(d['base'])))));P=set(i for c in json.loads(Path(d['source']).read_bytes())['cores']for i in c['slots']);R=[z for i,z in enumerate(T)if i not in P];D=[[[int(p)for p in x]for x in r]for r in d['global_lift']];
 B=[make(sum((p&1)<<i for i,p in enumerate(x))for x in D[j])for j in (2,1,0)];assert list(map(len,B))==[24,27,24];M=[]
 for q in seam['records']:
  z=list(next(iter(read(Path(q['path'])))));M.append((q['path'],z[:q['macro']]));assert z[q['macro']:]==R
 out=[]
 for k in range(3):
  literals=collections.defaultdict(list);S=collections.defaultdict(list);pairs=[];triples=[];direct=[];zero=[];n2=0;n3=0;
  for i,q in enumerate(R):
   x=q[k];m=rem(x,B[k]);S[m].append((i,x));
   if not m:zero.append((i,x))
  for f,Z in M:
   for i,z in enumerate(Z):literals[z[k]].append((f,i))
  for a0,A in S.items():
   for (i,u),(j,v) in combinations(A,2):
    n2+=1
    if u==v:continue
    z=u^v
    if z in literals:pairs.append([i,j,z,literals[z]]);
   for i,u in A:
    if u in literals:direct.append([i,u,literals[u]])
  for i,q in enumerate(R):
   x=q[k];m=rem(x,B[k]);
   for j,r in enumerate(R[i+1:],i+1):
    y=r[k];w=rem(y,B[k]);
    if not (m^w):continue
    for k0,z in S.get(m^w,[]):
     if k0<=j:continue
     n3+=1
     t=x^y^z;
     if t and t in literals and all(t!=r0 for r0 in (x,y,z)):triples.append([i,j,k0,t,literals[t]])
  L=dict(axis='uvw'[k],quotient_dim=[49,63,63][k]-len(B[k]),distinct_cosets=len(S),zero_residual_factors=zero,coset_pair_count=n2,coset_triplet_count=n3,exact_direct=direct,exact_pair_hits=pairs,exact_triple_hits=triples);out.append(L);print(L['axis'],len(zero),n2,n3,len(direct),len(pairs),len(triples),flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),seams=str(a.seams),axes=out,scope='Original residual factor quotient by complete global macro modal span. Test every 2- and 3-residual-input xor whose grades cancel; true match needs exact compactly lifted macro literal. Scope F2, not arbitrary mixing sequences.'),f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()
