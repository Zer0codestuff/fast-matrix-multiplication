"""Look for H+D of rank <=|H|, with a rank-one correction D wholly in the old packet."""
import collections,itertools,json,sys
from pathlib import Path
src=open('fmm_a793_three_helper_bridge_lift.py').read().split("out=[];t0=")[0]
exec(src)
F=json.load(open('FMM-A799-unpeelable-small-helpers-and-contacts.json'))
G=set(tuple(x)for x in json.load(open('FMM-A805-zero-sector-rigidity.json'))['closed']['4'])|set(tuple(x)for x in json.load(open('FMM-A802-four-helper-fixed-contact-closed.json'))['closed'])
HE=[tuple(S)for S,C in F['results']['4']['open'] if tuple(S)not in G]
def add(x,B):
 while x:
  z=x.bit_length()-1
  if z not in B:B[z]=x;return True
  x^=B[z]
 return False
def rank(V):
 B={}
 for v in V:add(v,B)
 return len(B)
def matrix_rank(x,e):
 M=(1<<e)-1;B={}
 while x:add(x&M,B);x>>=e
 return len(B)
def rs(T,dim,k):
 i,j=[x for x in range(3)if x!=k]
 return [xr(pair(y[i],y[j],dim[j])for y in T if y[k]>>t&1)for t in range(dim[k])]
def mod(x,B):
 for k,(u,q) in sorted(B.items(),reverse=True):
  if x>>k&1:x^=u
 return x
def fits(T,dim,maxr=4):
 Rs=[rs(T,dim,k)for k in range(3)]
 R=[rank(L)for L in Rs];r=max(R)
 if r>maxr:return False,r
 k=R.index(r);i,j=[x for x in range(3)if x!=k]
 B,P=comp(Rs[k]);d=dim[i];e=dim[j]
 q=maxr-r;Y=xorlist(P)
 if q==0:return rank(v for v in Y if v and matrix_rank(v,e)==1)==r,r
 if q>1:return None,r
 G=collections.defaultdict(list)
 for x,y in itertools.product(range(1,1<<d),range(1,1<<e)):
  z=pair(x,y,e);G[mod(z,B)].append(z)
 if rank(G.get(0,[]))>=r:return True,r
 for z,L in G.items():
  if z and rank(G.get(0,[])+L)==r+1:return True,r
 return False,r
B0=[comp([x[k]for x in base])for k in range(3)]
F0=[]
for H in HE:
 H0=[T0[i]for i in H]
 B=[comp([x[k]for x in H0])for k in range(3)]
 dims=[len(P)for Z,P in B]
 W=[tuple(coords(x[k],Z)for k,(Z,_) in enumerate(B))for x in H0]
 C0=[]
 for k,(Z,P) in enumerate(B):
  C=[(i,x)for i,x in enumerate(xorlist(P))if x and coords(x,B0[k][0]) is not None]
  if len(C)!=(1<<len(B0[k][1]))-1:C.append((1<<len(P),None))
  C0.append(C)
 R=collections.Counter();ok=[]
 for A0,B1,C in itertools.product(*C0):
  V=[A0,B1,C];d=[v+int(x is None)for v,(_,x) in zip(dims,V)]
  Y=[u for u,x in V]
  z,r=fits(W+[Y],d)
  R[z,r]+=1
  if z is not False:
   ok.append(dict(compact=Y,physical=[x for u,x in V],moda=d,rank_test=z,flatten_max=r))
 print(H,'type sizes',list(map(len,C0)),'counts',dict(R),'surviving kinds',len(ok),ok[:8],flush=True)
 F0.append(dict(helpers=H,types=list(map(len,C0)),counts=[[*k,v]for k,v in sorted(R.items(),key=str)],survivors=ok))
with open('FMM-A810-helper-correction-type-search.json','x')as f:
 json.dump(dict(packet=I,results=F0),f,indent=2);f.write('\n')
