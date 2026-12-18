"""Smallest partition stable under all future elementary shared-factor flips."""
from fmm_a26_integral_smith_basis import *
from fmm_a31_contact_census import coord

class DSU:
 def __init__(self,n):self.parent=list(range(n))
 def f(self,n):
   if self.parent[n]!=n:self.parent[n]=self.f(self.parent[n])
   return self.parent[n]
 def union(self,n,m):
   n,m=self.f(n),self.f(m)
   if n==m:return False
   self.parent[max(n,m)]=min(n,m);return True
 def groups(self):
   D=defaultdict(list)
   for i in range(len(self.parent)):D[self.f(i)].append(i)
   return list(D.values())

def bases(xs):
   A=[];Bm=[];m=0
   for x in xs:
      v=tuple(map(calc_mod,x))
      if not model(Bm+[v],True,False):A.append(x);Bm.append(v);m|=sm(x)
      elif not model(A+[x],False,False):
         A.append(x);Bm.append(v);m|=sm(x)
   return A,Bm,m,not model(Bm,True,False)

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();sh,T=data(a.input)
  V=[[primitive(t[k])[0] for t in T] for k in range(3)]
  D=[defaultdict(list) for _ in range(3)]
  for k in range(3):
     for i,w in enumerate(V[k]):D[k][w].append(i)
  U=DSU(len(T))
  for d in D:
     for rr in d.values():
        for j in rr[1:]:U.union(rr[0],j)
  done=[]
  P0={}
  for k in range(30):
     G=U.groups();allpairs=0;ss=Counter();contacts=[]
     for j in range(3):
        A=[]
        for r in G:
           key=(j,tuple(r))
           if key not in P0:P0[key]=bases([tuple(map(F,V[j][i])) for i in r])
           A.append(P0[key])
        for u,v in combinations(range(len(G)),2):
          B,Bm,b0,bok=A[u];C,Cm,c0,cok=A[v]
          if len(B)==len(C)==1:continue # exact collinear already in the initial partition
          if not b0&c0:continue
          if len(B)==1 and b0&c0!=b0:continue
          if len(C)==1 and b0&c0!=c0:continue
          ss['support_candidate']+=1
          if bok and cok and not model(Bm+[tuple((-x)%P for x in y) for y in Cm],True,False):continue
          ss['modular_candidate']+=1
          Z=model(B+[sc(y,-1) for y in C])
          if Z:
             ss['exact_contacts']+=1
             x=Z[0];b=mix(B,x[:len(B)])
             assert b==mix(C,x[len(B):])
             contacts.append(dict(mode=j,left=G[u],right=G[v],intersection_dim=len(Z),direction=primitive(b)[0]))
          assert time.monotonic()-start<a.seconds
     for z in contacts:U.union(z['left'][0],z['right'][0])
     done.append(dict(round=k,before=len(G),after=len(U.groups()),counts=ss,contacts=contacts))
     print(k,len(G),len(U.groups()),ss,flush=True)
     if not contacts:break
  assert not done[-1]['contacts']
  groups=U.groups();ans=dict(format=sh,rank=len(T),prime=P,rounds=done,final_packet_sizes=sorted(map(len,groups),reverse=True),
       nontrivial_final_packets=[r for r in groups if len(r)>1],
       scope='Elementary shared-factor flips remain within these packets; current factors stay in the original spans of their own packet.')
  with a.out.open('x') as q:json.dump(ans,q,indent=2);q.write('\n')
  print(ans['final_packet_sizes'][:20],flush=True)

if __name__=='__main__':main()
