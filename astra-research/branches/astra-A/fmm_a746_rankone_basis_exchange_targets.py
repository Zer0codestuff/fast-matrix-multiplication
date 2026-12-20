"""Generate genuine four-helper pencils from exact rank-one basis exchanges in the full paired span."""
import argparse,collections,itertools,json,time
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--depth',type=int,default=2);p.add_argument('--cap',type=int,default=1800);a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=[i for i in range(3)if i!=a.axis]
F=json.load(open(f'FMM-A735-full-physical-raw-rankone-axis{a.axis}-min1-seed2.json'));assert F['status']=='unsatisfiable'
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def xsum(G):
 x=0
 for u in G:x^=u
 return x
def add(x,V):
 while x:
  i=x.bit_length()-1
  if i not in V:V[i]=x;return True
  x^=V[i]
 return False
def rank(V):
 B={}
 for v in V:add(v,B)
 return len(B)
B0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')))
D=[(mask(t['first']),mask(t['second']),mask(t['anchors']))for t in F['verified_solutions']if len(t['anchors'])>1]
I=[1<<j for j in range(313)]
Hlist=[[21,119,206,274],[39,140,235,239],[50,77,79,83],[70,74,85,87],[97,210,295,305]]
Att=set(itertools.chain.from_iterable(Hlist))|{30,71,81,167,169,182}
def exchange(T,J,X,h):
 u,v,c0=X
 Q=[i for i,r in enumerate(J)if (r&c0).bit_count()%2]
 assert h in Q
 Z=T.copy();R=J.copy()
 for i in Q:
  w=list(Z[i])
  if i==h:w[s],w[t]=u,v
  else:w[a.axis]^=T[h][a.axis];R[i]^=J[h]
  if not all(w):return None
  Z[i]=tuple(w)
 return Z,R,Q
def opts_for(T,J,trace,aff):
 for h in Hlist:
  V={tuple(sorted(h))}
  for i in aff:
   if i not in h:V.update(tuple(sorted((*q,i)))for q in itertools.combinations(h,3))
  for H in V:
   z=sorted(set(T[i][a.axis]for i in H))
   if rank(z)!=2:continue
   zz=[0,z[0],z[1],z[0]^z[1]]
   pat=[zz.index(T[i][a.axis])for i in H]
   r=[J[i]for i in H]
   if r==[1<<i for i in H]and [T[i][a.axis]for i in H]==[B0[i][a.axis]for i in H]:continue
   yield dict(helpers=H,patterns=pat,inverse_masks=[str(v)for v in r],trace=trace,zv=zz,
    altered=[[i,list(T[i]),str(J[i])]for i in sorted(aff)if T[i]!=B0[i]or J[i]!=1<<i])
opts={};base=[];seen=set();rounds=collections.Counter()
def register(T,J,trace,aff):
 key=tuple(T)
 if key in seen:return
 seen.add(key);rounds[len(trace)]+=1
 for o in opts_for(T,J,trace,aff):
  k=tuple(sorted(zip(o['inverse_masks'],o['patterns'])))
  if k not in opts:opts[k]=o
for j,x in enumerate(D):
 H=set(bits(x[2]))
 if not H&Att:continue
 for i in H:
  Z=exchange(B0,I,x,i)
  if Z is None:continue
  T,J,aff=Z;r=[[j,i]]
  register(T,J,r,aff)
  base.append((T,J,r,set(aff)))
if a.depth>=2:
 for T,J,tr,aff in base:
  for j,x in enumerate(D):
   if len(seen)>=a.cap:break
   c0=x[2];Q=[i for i,v in enumerate(J)if(v&c0).bit_count()%2]
   if not set(Q)&(Att|aff)or len(Q)<2:continue
   for i in Q:
    Z=exchange(T,J,x,i)
    if Z is None:continue
    V,W,bb=Z;T1=tr+[[j,i]]
    register(V,W,T1,aff|set(bb))
  if len(seen)>=a.cap:break
print(a.axis,'states by depth',dict(rounds),'genuine target equations',len(opts),'cap',a.cap,flush=True)
with open(f'FMM-A746-rankone-basis-targets-free{a.axis}.json','x')as file:json.dump(dict(axis=a.axis,states=rounds,options=list(opts.values())),file,separators=(',',':'));file.write('\n')
