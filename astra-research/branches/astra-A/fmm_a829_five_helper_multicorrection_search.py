"""Two/three-core-term transfers from many verified rank-14 seeds, exact rank test when q<=1."""
import collections,itertools,json,random,time
from pathlib import Path
src=open('fmm_a810_helper_correction_type_search.py').read().split('F0=[]')[0]
exec(src)
assert a.seconds>0
HE=[tuple(x['helpers'])for x in json.load(open('FMM-A828-five-helper-conditioned-contact-frontier.json'))['open']]
new='FMM-A804-new-crossing-fixed-contact-exact-F2-313.json'
T=read(new);ct=collections.Counter(T);assert not counts-ct
V=tuple(sorted((ct-counts).elements()));assert len(V)==14;seeds.setdefault(V,new)
rng=random.Random(30131);deadline=time.monotonic()+a.seconds
def full_fits(T,maxr):
 B=[comp([x[k]for x in T])for k in range(3)]
 dim=[len(P)for Z,P in B]
 W=[tuple(coords(x[k],Z)for k,(Z,_) in enumerate(B))for x in T]
 R=[rs(W,dim,k)for k in range(3)];RR=[rank(L)for L in R];r=max(RR)
 if r>maxr:return False,r
 k=RR.index(r);i,j=[x for x in range(3)if x!=k]
 Y=R[k];Z,P=comp(Y);d=dim[i];e=dim[j]
 q=maxr-r;L=None
 if q==0:
  V=[v for v in xorlist(P)if v and matrix_rank(v,e)==1]
  if rank(V)==r:L=V
 elif q==1:
  G=collections.defaultdict(list)
  for u,v in itertools.product(range(1,1<<d),range(1,1<<e)):
   x=pair(u,v,e);G[mod(x,Z)].append(x)
  if rank(G.get(0,[]))>=r:L=G[0]
  else:
   for z,V in G.items():
    if z and rank(G.get(0,[])+V)==r+1:L=G.get(0,[])+V;break
 else:return None,r
 if L is None:return False,r
 E,PE=comp(L);assert len(PE)<=maxr
 U=[0]*len(PE)
 for g,y in enumerate(Y):
  t=coords(y,E);assert t is not None
  for s in bits(t):U[s]|=1<<g
 result=[]
 for t,u in zip(PE,U):
  if not u:continue
  x,y=fac(t,e);assert x and y
  v=[0]*3
  for q,z in zip([k,i,j],[u,x,y]):v[q]=xr(B[q][1][h]for h in bits(z))
  result.append(tuple(v))
 return result,r
out=[];found=None;t0=time.monotonic()
for m in [2,3]:
 A0=collections.defaultdict(list)
 for W,f in seeds.items():
  for S in itertools.combinations(W,m):
   A0[S].append((W,f))
 E0=list(A0);rng.shuffle(E0)
 if m==3:E0=E0[:1200]
 for H in HE:
  if time.monotonic()>deadline:break
  T0h=[T0[i]for i in H];C=collections.Counter()
  for S in E0:
   if time.monotonic()>deadline:break
   R,r=full_fits(T0h+list(S),len(H)+m-1)
   C['positive'if isinstance(R,list) else str(R),r]+=1
   if not isinstance(R,list):continue
   W,f=A0[S][0]
   W1=list((collections.Counter(W)-collections.Counter(S)).elements())
   result=[v for i,v in enumerate(T0)if i not in IS and i not in H]+W1+R
   verify(result);assert len(result)<=312
   found=f'FMM-A829-779-binary-exact-{len(result)}.json'
   with open(found,'x')as file:
    O=json.load(open(N))
    json.dump(dict(n=O['n'],m=len(result),**{s:[[int(w[k]>>j&1)for j in range(D[k])]for w in result]
           for k,s in enumerate('uvw')}),file,separators=(',',':'));file.write('\n')
   print('VERIFIED',found,'source',f,'core correction',S,'helpers',H,flush=True)
   break
  print(m,H,'candidate transfers',len(E0),'by rank',dict(C),'verified',found,flush=True)
  out.append(dict(core_remove=m,helpers=H,unique_corrections=len(E0),counts=[[*k,v]for k,v in sorted(C.items(),key=str)],found=found))
  if found:break
 if found or time.monotonic()>deadline:break
with open('FMM-A829-five-helper-multicorrection-search.json','x')as f:
 json.dump(dict(seeds=len(seeds),result=out,full_rank312=found,elapsed=time.monotonic()-t0),f,indent=2);f.write('\n')
