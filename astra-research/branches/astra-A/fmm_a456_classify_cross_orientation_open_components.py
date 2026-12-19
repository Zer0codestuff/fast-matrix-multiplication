"""Recognize full matrix multiplication tensors in the difficult cover components."""
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
import argparse,json,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span
from fmm_a396_coset_packet_koszul import compact
from fmm_a414_Vquot_matrix_algebra_structure import span,cols,rows,basis,xor

def mm233(slices):
 def mv(x,v):return sum(((y&v).bit_count()%2)<<j for j,y in enumerate(rows(x,6,6)))
 def matrix(B):return sum(sum(((v>>i)&1)<<j for j,v in enumerate(B))<<(6*i)for i in range(6))
 def mul(x,y):return matrix([mv(x,v)for v in cols(y,6,6)])
 S=basis(slices)
 if len(S)!=9:return None
 for c in span(S):
  if len(basis(rows(c,6,6)))!=6:continue
  M={mv(c,v):v for v in range(64)};assert len(M)==64;inv=matrix([M[1<<i]for i in range(6)]);G=set(mul(x,inv)for x in span(S));
  if not all(mul(a,b)in G for a in basis(G)for b in basis(G)):continue
  I=sum(1<<(7*i)for i in range(6));E=[x for x in G if x and mul(x,x)==x and len(basis(rows(x,6,6)))==2];R=None
  for e in E:
   for f in E:
    if f!=e and mul(e,f)==mul(f,e)==0 and (g:=I^e^f) in E:R=[e,f,g];break
   if R:break
  if not R:continue
  F={}
  for i in range(3):
   for j in range(3):
    E0={mul(mul(R[i],x),R[j])for x in G};
    if len(E0)!=2:break
    E0.remove(0);F[i,j]=E0.pop()
  if len(F)!=9:continue
  if not all(mul(F[i,j],F[k,l])==(F[i,l]if j==k else 0)for i,j in F for k,l in F):continue
  X=[mv(F[i,0],v)for i in range(3)for v in basis(cols(R[0],6,6))];assert len(basis(X))==6
  for i,j in F:
   for k in range(3):
    for l in range(2):assert mv(F[i,j],X[2*k+l])==(X[2*i+l]if k==j else 0)
  return dict(identity=hex(c),units={f'{i},{j}':hex(v)for (i,j),v in F.items()},basis=X,rank=15)
 return None

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--export',action='store_true');a=p.parse_args();start=time.monotonic();Z0=json.loads(a.source.read_bytes());Z=json.loads(Path(Z0['source']).read_bytes());u,v=map('uvw'.index,Z['pair']);w=3-u-v;master=Path(Z['source']);J=json.loads(master.read_bytes());n=J['n'];dim=[n[i]*n[(i+1)%3]for i in range(3)];seed=next(iter(read(master)));want=len(seed)
 def dense(pair):return sum(pair[1]<<(i*dim[v])for i in pos(pair[0]))
 original={(t[u],t[v]):i for i,t in enumerate(seed)};K=set(original)
 for f in reversed(Z['sources']):
  for S in read(Path(f['file'])):K.update((t[u],t[v])for t in S if t[u] and t[v]);
 for f in Z0['augmentations']:
  W=json.loads(Path(f).read_bytes());K.update(map(tuple,W['extra_dyads']))
 P=sorted(K,reverse=True);Y=[dense(k)for k in P];B={};D=list(range(len(P)))
 def root(x):
  while x!=D[x]:x=D[x]
  return x
 for j,x in enumerate(Y):
  h=add(B,x,1<<j)
  if h is not None:
   t=list(pos(h));r=root(t[0]);
   for q in t[1:]:D[root(q)]=r
 assert len(K)==Z0['dictionary'] and len(B)==Z0['rank'];components=defaultdict(list)
 for j in range(len(P)):components[root(j)].append(j)
 R=[];stats=Counter();seen=Counter()
 for cid,L in sorted(components.items(),key=lambda z:len(z[1])):
  inds=sorted(original[P[j]]for j in L if P[j]in original);X=[seed[i]for i in inds];t=len(X);H={}
  for z in X:add(H,z[w],0)
  q=t-1-len(H);shape=(len(L),t,len(H));open0=any((r['size'],r['baseline'],r['target'])==shape and r['status'].startswith('incomplete')for r in Z0['components']);
  if not open0:continue
  seen[shape]+=1;C=[compact([z[i]for z in X])for i in range(3)];dims=[d for d,_ in C];slices=[];fr=[];
  for i in range(3):
   j=(i+1)%3;k=(i+2)%3;A=[0]*dims[i];
   for x,y,z in zip(C[i][1],C[j][1],C[k][1]):
    dy=sum(z<<(q0*dims[k])for q0 in pos(y));
    for q0 in pos(x):A[q0]^=dy
   fr.append(len(basis(A)));slices.append(A)
  r0=None
  if sorted(fr)==[6,6,9]and sorted(dims)==[6,6,9]:r0=mm233(slices[dims.index(9)])
  status='known-mm233'if r0 and t==15 else 'open';stats[status]+=1;rec=dict(nominal_shape=shape,slots=inds,factor_dims=dims,flattenings=fr,classical_core=r0,status=status)
  if a.export and status=='open':
   fp=a.out.with_name(a.out.stem+f'-{t}-export.json');target=[0]*dim[w]
   for z in X:
    for i in pos(z[w]):target[i]^=dense((z[u],z[v]))
   with fp.open('x')as f:json.dump(dict(source=str(a.source),pair=Z['pair'],n=n,dims=dim,source_component=cid,candidate=t,pairs=[P[j]for j in L],dyads=[hex(Y[j])for j in L],target_slices=list(map(hex,target)),target_rank=len(H),slots=t,coset_sizes=[],exterior_start=len(L),baseline_terms=[list(z)for z in X],original_slots=inds),f,separators=(',',':'));f.write('\n')
   rec['export']=str(fp)
  print(dict(shape=shape,dims=dims,flats=fr,slots=inds,status=status),flush=True);R.append(rec)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),pair=Z['pair'],summary=stats,records=R,rank15_theorem='https://doi.org/10.1515/dma-2026-0015',elapsed=time.monotonic()-start,scope='Reconstruct all open dictionary components from raw atom columns and actual original slot factors. Exact algebra certificate of an isomorphism to <3,2,3> uses invertible normalization and verified 3×3 matrix units with multiplicity two, not merely matching dimensions. Remaining components are still open.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
