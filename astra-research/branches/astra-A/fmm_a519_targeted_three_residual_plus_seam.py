"""Use exact three-residual XOR contacts to open the full 7×7×9 seam by 0–2 plus moves."""
from pathlib import Path
from itertools import permutations,product
import argparse,json,collections,random
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos
from fmm_a492_verified_mixed_bridge_seed_generator import coeff

def mod(a,b,k,dir,add):
 i,j=(k+1)%3,(k+2)%3
 if dir:i,j=j,i
 x,y=list(a),list(b);x[j]^=b[j];y[i]^=a[i]
 if not add:return [tuple(x),tuple(y)]
 z=list(a);z[k]^=b[k];z[j]=b[j];return [tuple(x),tuple(y),tuple(z)]

def paths(S,i,j,k):
 a,b=S[i],S[j];r=a[k]^b[k];
 for z in range(3):
  if z==k or a[z]!=b[z]:continue
  for d in (0,1):
   x,y=mod(a,b,z,d,False);T=S.copy();T[i]=x;T[j]=y;sel=[l for l in (i,j)if T[l][k]==r];
   for e in sel:yield T,e,0,(z,d)
 for d in (0,1):
  x,y,w=mod(a,b,k,d,True);assert w[k]==r;T=S.copy();T[i]=x;T[j]=y;T.append(w);yield T,len(T)-1,1,(k,d)

def norm0(W):
 S=set(tuple(z)for z in W if all(z));
 # Duplicate terms cancel over F2, not set-union. Use parity before the rank-one merges.
 S={z for z,n in collections.Counter(tuple(q)for q in W if all(q)).items()if n%2};
 while True:
  R={};a=b=k=None
  for z in sorted(S):
   for i in range(3):
    p=(i,z[(i+1)%3],z[(i+2)%3]);
    if p in R:a,b,k=z,R[p],i;break
    R[p]=z
   if a is not None:break
  if a is None:return tuple(sorted(S))
  S.remove(a);S.remove(b);D=list(a);D[k]^=b[k];D=tuple(D)
  if all(D):
   if D in S:S.remove(D)
   else:S.add(D)

def flip_near(S,front):
 A=[collections.defaultdict(list)for _ in range(3)];
 for i,z in enumerate(S):
  for k,x in enumerate(z):A[k][x].append(i)
 done=set();
 for i in front:
  for k in range(3):
   for j in A[k][S[i][k]]:
    if i==j:continue
    key=(min(i,j),max(i,j),k)
    if key in done:continue
    done.add(key)
    for d in (0,1):
     x,y=mod(S[i],S[j],k,d,False);Q=list(S);Q[i]=x;Q[j]=y;yield norm0(Q),(x,y)

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--depth',type=int,default=3);p.add_argument('--beam',type=int,default=80);a=p.parse_args();d=json.loads(a.source.read_bytes());seam=json.loads(Path(d['seams']).read_bytes());R={x['path']:x for x in seam['records']};T={p0:list(next(iter(read(Path(p0)))))for p0 in R};
 dims=(49,63,63);E=coeff(next(iter(T.values())),*dims);init=[];count=collections.Counter();best=999;bestseed=None;seen=set();rr=random.Random(519)
 for ax,z in enumerate(d['axes']):
  for i,j,k,m,literals in z['exact_triple_hits']:
   for path,mi in literals:
    n=R[path]['macro'];res=[x+n for x in (i,j,k)];S0=T[path];assert S0[mi][ax]==m
    for u,v,w in permutations(res):
     for S,h,c,f1 in paths(S0,u,v,ax):
      for X,h1,e,f2 in paths(S,h,w,ax):
       assert X[h1][ax]==X[mi][ax];
       for di in (0,1):
        Q=X.copy();r,s=mod(Q[h1],Q[mi],ax,di,False);Q[h1]=r;Q[mi]=s;Y=norm0(Q);count[n,c+e,len(Y)]+=1;
        if Y in seen:continue
        seen.add(Y);F=set(Q)-set(S0);meta=dict(file=path,macro=n,axis=ax,triple=res,product=mi,added=c+e,rank=len(Y),first=f1,second=f2,final=di);init.append((Y,F,meta));
        if len(Y)<best:best=len(Y);bestseed=(Y,meta);
 print('initial',len(init),'best',best,'counts',sorted(count.items()),flush=True);B=init;visited=len(init);results=[];
 for dep in range(a.depth):
  rr.shuffle(B);B.sort(key=lambda z:(len(z[0]),-len(z[1])));Q=[];old=best
  for S,F,h in B[:a.beam]:
   initial={j for j,z in enumerate(S)if z in F};
   if not initial:continue
   for X,L in flip_near(S,initial):
    if X in seen or len(X)>min(316,best+2):continue
    seen.add(X);visited+=1;h0=dict(**h);h0['continuation_depth']=dep+1;h0['rank_after']=len(X);Q.append((X,set(L),h0));
    if len(X)<best:best=len(X);bestseed=(X,h0)
  results.append([dep+1,len(Q),old,best]);B=Q;print('depth',dep+1,len(Q),'best',best,flush=True)
  if best<=312:break
 candidate=None
 if bestseed is not None:
  X,h=bestseed;assert coeff(X,*dims)==E;fn=a.out.with_name(a.out.stem+f'-BEST-RANK{len(X)}-BINARY.json');
  with fn.open('x')as fp:json.dump(dict(n=[7,7,9],m=len(X),**{c:[[zz[i]>>k&1 for k in range(dims[i])]for zz in X]for i,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n');
  candidate=dict(path=str(fn),rank=len(X),construction=h)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),initial_counts=[[*k,z]for k,z in sorted(count.items())],initial_unique=len(init),visited=visited,beam=results,verified_best=candidate,scope='Full-size F2 exact seam opening using all discovered three-residual literal contacts. A plus or preexisting same-axis flip creates the first intermediate xor, then the second contacts the actual macro term; local continuation is bounded and not exhaustive beyond census.'),f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()
