"""Check every direct rational same-pair collision between these exact-support core packets."""
from pathlib import Path
from itertools import combinations
import argparse,json,time
import sympy as sp

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();tick=time.monotonic();Z=json.loads(a.source.read_bytes());T0=json.loads(Path(Z['source']).read_bytes());T1=json.loads(Path(T0['source']).read_bytes());T2=json.loads(Path(T1['source']).read_bytes());N=json.loads(Path(T2['source']).read_bytes());cores=[q['slots']for q in Z['cores']];assert len(cores)==4;
 def basis(P):
  S=sp.Matrix(P).rref()[0];return [(next(j for j,x in enumerate(r)if x),r)for r0 in range(S.rows)if any(r:=list(S[r0,:]))];
 def red(B,x):
  x=list(x)
  for i,t in B:
   if x[i]:x=[v-x[i]*w for v,w in zip(x,t)]
  return x
 C=[[basis([N[k][i]for i in P])for k in 'uvw']for P in cores];stats=[];hits=[];
 for j,A in enumerate(cores):
  L=[]
  for i in range(N['m']):
   if i in A:continue
   d=[not any(red(B,N[k][i]))for k,B in zip('uvw',C[j])]
   if sum(d)>=2:L.append(dict(slot=i,axes=[k for k,x in zip('uvw',d)if x]))
  stats.append(dict(core=j,slots=A,factor_dims=list(map(len,C[j])),individual_pair_contacts=L));
 R=[]
 for i,j in combinations(range(len(cores)),2):
  A,B=C[i],C[j];d=[len(X)+len(Y)-len(basis([u for j,u in X+Y]))for X,Y in zip(A,B)];R.append(dict(first=i,second=j,rational_intersections=d));
  if sum(x>0 for x in d)>=2:hits.append((i,j))
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),core_data=stats,pair_intersections=R,pairs_with_two_axes_intersecting=hits,elapsed=time.monotonic()-tick,scope='This is an exact rational modal-span necessary test. Any local physical-tensor symmetry preserves each core’s own axis spaces; a direct pair merger can occur only if an outside literal term lies in at least two such spaces, or if two independently altered cores intersect on at least two modes. A lack of such contact is sufficient to rule out direct pair merger in this restricted class, not more general cross-span mixing.'),fp,indent=2);fp.write('\n')
 print(dict(outside_literal_hits=sum(len(z['individual_pair_contacts'])for z in stats),cross_core_double_hits=hits,intersections=[z['rational_intersections']for z in R],elapsed=time.monotonic()-tick),flush=True)
if __name__=='__main__':main()
