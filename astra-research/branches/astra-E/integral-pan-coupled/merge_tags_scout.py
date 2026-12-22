from sparse_zero import Template
from itertools import product,combinations
from collections import defaultdict,Counter
import json
def parts(h):
 T=Template(h)
 for bit in (0,1):
  for i,j,k in combinations(range(T.d),3):
   for args in ((i,j,k),(i,k,j)):
    for l,row in enumerate(T.symmetric(bit,*args)):
     for n,(s,F) in enumerate(T.expand([row])):yield ('S',bit,args,l,n),s,F
  for i,j in combinations(range(T.d),2):
   for l,row in enumerate(T.repeated(bit,i,j)):
    for n,(s,F) in enumerate(T.expand([row])):yield ('R',bit,(i,j),l,n),s,F
  for i in range(T.d):
   for l,row in enumerate(T.pure(bit,i)):
    for n,(s,F) in enumerate(T.expand([row])):yield ('D',bit,(i,),l,n),s,F
 for bit,i,j,k in product(range(2),range(T.d),range(T.d),range(T.d)):
  for l,row in enumerate(T.mixed(bit,i,j,k)):
   for n,(s,F) in enumerate(T.expand([row])):yield ('M',bit,(i,j,k),l,n),s,F
def can(s,F):
 G=[]
 for q in F:
  A=tuple(sorted(q.items()));z=A[0][1]
  L=tuple((i,v*z)for i,v in A)
  s*=z;G.append(L)
 return s,tuple(G)
def run(h,which):
 Z=[(t,*can(s,F)) for t,s,F in parts(h)]
 for a in range(3):
  b,c=(a+1)%3,(a+2)%3
  G=defaultdict(list)
  for t,s,V in Z:G[V[b],V[c]].append((t,s,V))
  E=Counter();new=[];examples=[]
  for L in G.values():
   if len(L)==1:new+=L;continue
   X=Counter()
   for t,p,F in L:
    for i,v in F[a]:X[i]+=p*v
   k=max(map(abs,X.values()),default=0)
   if k>=len(L):new+=L;continue
   tag=tuple(sorted(Counter(t[0]for t,_,_ in L).items(),key=str))
   E[(len(L),k,tag)]+=1
   examples.append(dict(incoming=[(t,p)for t,p,F in L],old_F=[F[a]for _,_,F in L],max=k,dyads=[L[0][2][q]for q in (b,c)]))
   for j in range(k):
    W=tuple((i,v//abs(v))for i,v in sorted(X.items())if abs(v)>j);s=W[0][1]
    F=list(L[0][2]);F[a]=tuple((i,v*s)for i,v in W)
    new.append(('T'+str([t for t,_,F in L]),s,tuple(F)))
  print(a,E)
  json.dump(examples,open(f'merge-examples-{h}-leg{a}.json','w'),separators=(',',':'))
  Z=new
if __name__=='__main__':run(4,0)
