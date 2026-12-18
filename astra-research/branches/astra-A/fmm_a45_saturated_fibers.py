"""Saturate the projected column lattice at 3 and find new rank-one residue fibers."""
from fmm_a39_mod3_small_circuits import *
from fmm_a29_principal_parts import addmap

class BitBasis:
 def __init__(self,m):
   self.mask=(1<<m)-1;self.B=[]
 def reduce(self,t,trace=None):
   a,b=t;z=dict(trace) if trace is not None else None
   for i,x,y in self.B:
      if a&i:
         a,b=tradd((a,b),(x[1],x[0]),self.mask)
         if z is not None:addmap(z,y,-1,3)
      elif b&i:
         a,b=tradd((a,b),x,self.mask)
         if z is not None:addmap(z,y,1,3)
   return (a,b),z
 def insert(self,t,trace=None):
   x,z=self.reduce(t,trace);s=x[0]|x[1]
   if not s:return False,z
   p=s&-s
   if x[1]&p:
      x=(x[1],x[0])
      if z is not None:z={i:(-v)%3 for i,v in z.items()}
   self.B.append((p,x,z));return True,z

def saturation(X,m):
   T=BitBasis(m);steps=[];S=[]
   old=BitBasis(m)
   for x in X:old.insert(packd(x))
   for j,x in enumerate(X):
     n=0;x=dict(x)
     while True:
       good,c=T.insert(packd(x),{j:1})
       if good:break
       assert c.get(j)==1 and n<12
       for i,r in c.items():
         if i!=j:addmap(x,S[i],r if r==1 else -1)
       assert x and all(v%3==0 for v in x.values())
       x={i:v//3 for i,v in x.items()}
       n+=1;steps.append(dict(j=j,coefficients=sorted(c.items())))
     S.append(x)
   assert len(S)==len(T.B)
   return S,T,old,steps

def vector(t,n):
   a,b=t
   return [1 if (a>>i)&1 else 2 if (b>>i)&1 else 0 for i in range(n)]
def subspace(m,n,F,E,old):
   A=defaultdict(list)
   for i,x in enumerate(F):A[norm(pack(x))].append(i)
   found=[];T=0
   for bs,rr in A.items():
     b=vector(bs,m);V=BitBasis(m*n);Z=[]
     for j in range(n):
       Y={i*n+j:x for i,x in enumerate(b) if x}
       Z.append(packd(Y))
     K=[]
     for j,q in enumerate(Z):
       u,_=E.reduce(q)
       ok,c=V.insert(u,{j:1})
       if not ok:K.append(c)
     E0=BitBasis(m*n)
     cand=[]
     for c in K:
       z=(0,0)
       for i,x in c.items():
          r=Z[i];z=tradd(z,r if x==1 else (r[1],r[0]),E.mask)
       assert E.reduce(z)[0]==(0,0)
       w=old.reduce(z)[0]
       if E0.insert(w)[0]:
          cand.append([(i,x) for i,x in sorted(c.items())]);T+=1
     if cand:found.append(dict(fixed_direction=b,existing_indices=rr,kernel_dimension=len(K),new_mod3_directions=cand))
   return found,T,len(A)

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path);p.add_argument('--mode',type=int,default=-1)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input);D=[list(map(primitive,t)) for t in T]
  V=[[x[k][0] for x in D] for k in range(3)];R=[]
  for k in range(3):
     if a.mode not in (-1,k):continue
     Y=[]
     for i,j in [((k+1)%3,(k+2)%3),((k+2)%3,(k+1)%3)]:
       m,n=len(V[i][0]),len(V[j][0]);X=[tensor(x,y) for x,y in zip(V[i],V[j])]
       S,E,old,steps=saturation(X,m*n)
       res,L,A=subspace(m,n,V[i],E,old)
       print(k,i,len(old.B),len(steps),A,L,len(res),flush=True)
       Y.append(dict(fixed=i,old_rank_mod3=len(old.B),index_log3=len(steps),known_dirs_mod3=A,
              new_fibers=res,sum_fiber_new_dimensions=L,saturation_steps=steps))
       assert time.monotonic()-start<a.seconds
     R.append(dict(mode=k,fibers=Y))
  ans=dict(format=shape,rank=len(T),results=R,
       scope='Only rank-one mod-3 fibers with one of the known residue directions; this is a lifting target inventory, not a rational rank-one certificate.')
  with a.out.open('x') as q:json.dump(ans,q,indent=2);q.write('\n')
if __name__=='__main__':main()
