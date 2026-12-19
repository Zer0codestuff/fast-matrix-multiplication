"""All rank-one dyads supported on one or two original dictionary matroid components."""
from pathlib import Path
from collections import defaultdict
from itertools import combinations
import argparse,subprocess,json,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,add,pos

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--transpose',action='store_true');p.add_argument('--input',type=Path);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());u,v=map('uvw'.index,Z['pair']);source=Path(Z['source']);J=json.loads(source.read_bytes());n=J['n'];dim=[n[i]*n[(i+1)%3]for i in range(3)];seed=next(iter(read(source)))
 if a.transpose:u,v=v,u
 original={(t[u],t[v])for t in seed};K=set(original)
 for f in Z['sources']:
  for S in read(Path(f['file'])):K.update((t[u],t[v])for t in S if t[u] and t[v])
 P=sorted(K,reverse=a.transpose);B={};D=list(range(len(P)));A=[]
 def root(x):
  while x!=D[x]:x=D[x]
  return x
 for j,(u0,v0) in enumerate(P):
  x=sum(v0<<(i*dim[v])for i in pos(u0));h=add(B,x,1<<j)
  if h is None:A.append((j,x))
  else:
   t=list(pos(h));r=root(t[0]);
   for q in t[1:]:D[root(q)]=r
 C=defaultdict(list)
 for j,x in A:C[root(j)].append(x)
 count=[len(V)for V in C.values()];assert sum(count)==Z['rank'] and all(i<=20 for i in count)
 f=a.input or a.out.with_suffix('.txt');
 with f.open('x')as q:
  print(dim[u],dim[v],len(C),file=q)
  for V in C.values():
   print(len(V),file=q);mask=(1<<dim[v])-1
   for x in V:print(*(x>>(i*dim[v])&mask for i in range(dim[u])),file=q)
 with f.open()as q:r=subprocess.run(['tmp/fmm_a386_dyad_component_span_closure',*((['reverse'])if a.transpose else [])],stdin=q,capture_output=True,text=True,timeout=500,check=True)
 L=r.stdout.splitlines();count1,intra,inter=map(int,L[0].split());assert count1==sum(((1<<i)-1)*((1<<j)-1)for i,j in combinations(count,2));E=set(tuple(map(int,l.split()))for l in L[1:1+intra]);F=set(tuple(map(int,l.split()))for l in L[1+intra:]);assert len(E)==intra and len(F)==inter and not E&F and K<=E
 U=E-K;V=F
 if a.transpose:U={(b,a)for a,b in U};V={(b,a)for a,b in V}
 with a.out.open('x')as q:json.dump(dict(source=str(a.source),pair=Z['pair'],rank=Z['rank'],components=len(C),transpose=a.transpose,intra_coefficients=sum((1<<i)-1 for i in count),inter_coefficients=count1,existing=len(K),new_intra=len(U),new_inter=len(V),extra_dyads=sorted(U|V),new_inter_dyads=sorted(V),elapsed=time.monotonic()-start,scope='Exhausted nonzero vectors in each component and exact rank-one sums across every two distinct original components. Their supports in the direct sum are unique. No claim for dyads requiring three or more original components.'),q,indent=2);q.write('\n')
 print(dict(pair=Z['pair'],intra=len(U),inter=len(V),tests=count1,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
