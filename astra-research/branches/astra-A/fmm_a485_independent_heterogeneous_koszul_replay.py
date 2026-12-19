"""Independent straight coefficient replay of A480, no A480 or A477 ranks reused."""
from pathlib import Path
from itertools import combinations,product
import argparse,json,math
from fmm_a479_independent_multiplexed_packet_audit import bas_primary,rank,idx

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();d=json.loads(a.source.read_bytes());T=json.loads(Path(json.loads(Path(d['source']).read_bytes())['source']).read_bytes())['cores'][3]['canonical_slots'];R=[];done=set();
 for G in d['classes']:
  if G['bound']<4*d['size']:continue
  rep=G['rep'];Z=tuple(tuple(T[j][i]for j in rep)for i in range(3));X=[bas_primary(a)for a in Z];B=[max(x).bit_length()for x in X];assert B==G['modal']
  for J,P in G['members']:
   assert sorted(P)==list(range(len(rep))) and tuple(J)not in done;done.add(tuple(J));
   for e in range(3):
    z=[T[j][e]for j in J];r=list(Z[e]);
    for mask in range(1,1<<len(J)):
     x=y=0
     for j in idx(mask,len(J)):x^=z[j];y^=r[P[j]];
     assert bool(x)==bool(y)
  M=[(u<<(B[0]*i),v<<(B[1]*i)if i<3 else v|(v<<B[1])|(v<<(2*B[1])),w<<(B[2]*i))for i in range(4)for u,v,w in zip(*X)];D=[4*B[0],3*B[1],4*B[2]];F=G['certificate'];assert F is not None
  k=F['axis'];p0=F['exterior'];c=F['compressed'];f=F['projection'];x,y=[j for j in range(3)if j!=k];
  # Build true dense compressed slice rows by first collecting tensor coefficients.
  L=[[[0]*D[x] for _ in range(D[y])] for _ in range(c)];
  for t in M:
   for i,z in enumerate(f):
    if (t[k]&z).bit_count()%2:
     for m,n in product(idx(t[y],D[y]),idx(t[x],D[x])):L[i][m][n]^=1
  D1=list(combinations(range(c),p0));D2=list(combinations(range(c),p0+1));A=[]
  for subset,m in product(D2,range(D[y])):
   q=0
   for j in subset:
    col=D1.index(tuple(t for t in subset if t!=j));
    for n,z in enumerate(L[j][m]):q^=z<<(col*D[x]+n)
   A.append(q)
  h=rank(A);assert h==F['matrix_rank'];s=math.comb(c-1,p0);assert F['scale']==s and (h+s-1)//s==4*d['size'];R.append((rep,h,s,len(G['members'])));
 print('verified',len(R),'type representatives',len(done),'original packets',flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),verified_packets=len(done),verified_types=R,scope='Actual coefficient-level compressed tensor expansion followed by explicit Koszul row construction, lowest-pivot binary rank, and exhaustive equality of relabeled factor kernel masks.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
