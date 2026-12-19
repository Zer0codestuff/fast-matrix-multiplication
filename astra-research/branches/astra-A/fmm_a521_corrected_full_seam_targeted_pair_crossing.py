"""Near-complete full-rank seam opening on corrected quotient pair contacts, with a locality-aware continuation."""
from pathlib import Path
from itertools import permutations
import argparse,json,collections,random
from fmm_a384_dyad_dictionary_bruteforce_audit import read
from fmm_a492_verified_mixed_bridge_seed_generator import coeff
from fmm_a519_targeted_three_residual_plus_seam import mod,paths,norm0

def neighbors(S,active):
 buckets=[collections.defaultdict(list)for _ in range(3)];
 for i,t in enumerate(S):
  for k,x in enumerate(t):buckets[k][x].append(i)
 done=set();P=set(S)
 for i in active:
  for k in range(3):
   for j in buckets[k][S[i][k]]:
    if i==j:continue
    K=min(i,j),max(i,j),k
    if K in done:continue
    done.add(K)
    for d in (0,1):
     x,y=mod(S[i],S[j],k,d,False);Q=list(S);Q[i]=x;Q[j]=y;X=norm0(Q);yield X,set(X)-P,(i,j,k,d)

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--depth',type=int,default=5);p.add_argument('--beam',type=int,default=70);p.add_argument('--triples',type=int,default=0);p.add_argument('--max-macro',type=int,default=62);a=p.parse_args();d=json.loads(a.source.read_bytes());seam=json.loads(Path(d['seams']).read_bytes());R={x['path']:x for x in seam['records']if x['macro']<=a.max_macro};T={p0:list(next(iter(read(Path(p0)))))for p0 in R};dims=(49,63,63);E=coeff(next(iter(T.values())),*dims);B0=Path('FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json');G=list(next(iter(read(B0))));A=json.loads(Path(json.loads(Path(seam['source']).read_bytes())['source']).read_bytes());P=set(i for q in A['cores']for i in q['slots']);F0=set(t for i,t in enumerate(G)if i not in P);assert len(F0)==253
 def lost(S):return len(F0-set(S))
 init=[];cnt=collections.Counter();best=None;cross=None;visited=set();rr=random.Random(521)
 def add(S,X,lab,key):
  nonlocal best,cross
  assert X[lab[0]][lab[1]]==X[lab[2]][lab[1]]
  for d0 in (0,1):
   i,k,mi=lab;r,s=mod(X[i],X[mi],k,d0,False);Q=X.copy();Q[i]=r;Q[mi]=s;Y=norm0(Q);l=lost(Y);cnt[key['type'],key['macro'],key['added'],len(Y),int(bool(l))]+=1;
   if Y in visited:continue
   visited.add(Y);D=set(Y)-set(S);f=dict(**key);f.update(rank0=len(Y),last_flip=[i,mi,k,d0],missing_outside=l,cont=[]);init.append((Y,D,f));
   if best is None or (len(Y),-l)<(len(best[0]),-lost(best[0])):best=(Y,f)
   if l and (cross is None or (len(Y),-l)<(len(cross[0]),-lost(cross[0]))):cross=(Y,f)
 nt=0
 for k,Z in enumerate(d['axes']):
  for i,j,z,H in Z['exact_pair_hits']:
   for path,mi in H:
    if path not in T:continue
    n=R[path]['macro'];S=T[path];
    for u,v in [(i+n,j+n),(j+n,i+n)]:
     for Y,h,c,f1 in paths(S,u,v,k):add(S,Y,(h,k,mi),dict(file=path,macro=n,axis=k,active=[u,v,mi],type='pair',added=c,first=f1));
  for i,j,l,z,H in Z['exact_triple_hits'][:a.triples]:
   for path,mi in H:
    if path not in T:continue
    n=R[path]['macro'];S=T[path];
    for u,v,w in permutations([i+n,j+n,l+n]):
     for X,h,c,f1 in paths(S,u,v,k):
      for Y,j0,e,f2 in paths(X,h,w,k):add(S,Y,(j0,k,mi),dict(file=path,macro=n,axis=k,active=[u,v,w,mi],type='triple',added=c+e,first=f1,second=f2));
 print('initial',len(init),'best',len(best[0])if best else None,'cross',len(cross[0])if cross else None,flush=True)
 B=init;profiles=[];
 for dep in range(a.depth):
  rr.shuffle(B);B.sort(key=lambda z:(len(z[0]),-lost(z[0]),-len(z[1])));Q=[];
  for S,F,h in B[:a.beam]:
   ids=[i for i,z in enumerate(S)if z in F];
   for Y,G0,key in neighbors(S,ids):
    if Y in visited or len(Y)>min(316,len(best[0])+2):continue
    visited.add(Y);l=lost(Y);f=dict(**h);f.update(cont=h['cont']+[key],rank_after=len(Y),missing_outside=l);Q.append((Y,G0,f));
    if (len(Y),-l)<(len(best[0]),-lost(best[0])):best=(Y,f)
    if l and (cross is None or (len(Y),-l)<(len(cross[0]),-lost(cross[0]))):cross=(Y,f)
  B=Q;print(dep+1,len(Q),'best',len(best[0]),'cross',len(cross[0])if cross else None,flush=True);profiles.append([dep+1,len(Q),len(best[0]),len(cross[0])if cross else None]);
  if len(best[0])<=312:break
 V={};
 for t,X in [('best',best),('seam',cross)]:
  if X is None:continue
  S,h=X;assert coeff(S,*dims)==E;f=a.out.with_name(a.out.stem+f'-{t.upper()}-RANK{len(S)}-BINARY.json');
  with f.open('x')as fp:json.dump(dict(n=[7,7,9],m=len(S),**{c:[[zz[i]>>k&1 for k in range(dims[i])]for zz in S]for i,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n');
  V[t]=dict(path=str(f),rank=len(S),missing_original_outer_terms=lost(S),construction=h);
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),initial=len(init),visited=len(visited),seed_counts=[[*k,z]for k,z in sorted(cnt.items())],profiles=profiles,verified=V,scope='Corrected quotient census pair/triple contacts, then full 313-scale ambient seam flips. New seam motion is tracked by actual changed outside terms, not by whether the path visited a cross temporarily. Both best and best seam verified on complete F2 matrix multiplication coefficients.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
