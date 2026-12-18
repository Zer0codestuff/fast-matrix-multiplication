"""Enumerate all minimal mod-3 dependencies of up to five primitive pair columns."""
from fmm_a38_small_support_lattice import *
from fmm_a29_principal_parts import deps3

def pack(v):
    a=b=0
    for i,x in enumerate(v):
      q=x%3
      if q==1:a|=1<<i
      elif q==2:b|=1<<i
    return a,b

def packd(v):
    a=b=0
    for i,x in v.items():
      q=x%3
      if q==1:a|=1<<i
      elif q==2:b|=1<<i
    return a,b

def tradd(x,y,M):
    a,b=x;c,d=y
    e=M^ (a|b);f=M^(c|d)
    return ((a&f)|(e&c)|(b&d),(b&f)|(e&d)|(a&c))

def norm(t):
   a,b=t;z=a|b
   return (a,b) if z&-z&a else (b,a)

def rank(X,M):
   Q={}
   for t in X:
      a,b=t
      for i,z in Q.items():
        if a&i:a,b=tradd((a,b),(z[1],z[0]),M)
        elif b&i:a,b=tradd((a,b),z,M)
      s=a|b
      if s:Q[s&-s]=norm((a,b))
   return len(Q)

def sets(X,maxs=5):
   d=defaultdict(list)
   for i,z in enumerate(X):d[norm(pack(z))].append(i)
   V=sorted(d);m=(1<<len(X[0]))-1;L=set()
   for x,y in combinations(V,2):
     p,q=norm(tradd(x,y,m)),norm(tradd(x,(y[1],y[0]),m))
     u={x,y}
     if p in d:u.add(p)
     if q in d:u.add(q)
     if len(u)>=3:L.add(tuple(sorted(u)))
   J=set()
   for g in d.values():
      for u in range(2,min(len(g),maxs)+1):
         J.update(combinations(g,u))
   for l in L:
      if len(l)<3:continue
      rr=[(g,t) for g in l for t in d[g]]
      for u in range(3,min(len(rr),maxs)+1):
        for ts in combinations(rr,u):
           if len({g for g,_ in ts})<3:continue
           J.add(tuple(sorted(t for _,t in ts)))
   return J,len(L)

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);p.add_argument('--max-size',type=int,default=5);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input);D=[list(map(primitive,t)) for t in T]
  V=[[x[k][0] for x in D] for k in range(3)]
  M=[(1<<len(v[0]))-1 for v in V]
  A=[sets(x,a.max_size) for x in V];out=[]
  for k in range(3):
     i,j=(k+1)%3,(k+2)%3
     R=[tensor(b,c) for b,c in zip(V[i],V[j])]
     C=[packd(w) for w in R];lim=(1<<(len(V[i][0])*len(V[j][0])))-1
     Y=[pack(v) for v in V[i]];Z=[pack(v) for v in V[j]]
     S=A[i][0]|A[j][0];ret=[];counts=Counter()
     for u in sorted(S,key=lambda t:(len(t),t)):
       s=len(u);r0=rank([Y[n] for n in u],M[i]);r1=rank([Z[n] for n in u],M[j])
       if r0+r1>s:continue
       z=[C[n] for n in u]
       if rank(z,lim)!=s-1 or any(rank(z[:f]+z[f+1:],lim)!=s-1 for f in range(s)):continue
       K=deps3([R[n] for n in u]);assert len(K)==1 and len(K[0])==s
       p0=4-len(model([tuple(map(F,V[i][n])) for n in u])) if s==4 else s-len(model([tuple(map(F,V[i][n])) for n in u]))
       q0=s-len(model([tuple(map(F,V[j][n])) for n in u]))
       counts[s]+=1
       ret.append(dict(ids=u,mod3_coefficients=[K[0][f] for f in range(s)],Q_ranks=[p0,q0],mod3_factor_ranks=[r0,r1]))
     out.append(dict(mode=k,tested_supports=len(S),circuits_by_size=counts,circuits=ret))
     print(k,len(S),counts,flush=True)
     assert time.monotonic()-start<a.seconds
  report=dict(format=shape,rank=len(T),results=out,
      proof='All minimal circuits on a side of rank <=2; if rank 2 has just two distinct direction classes, any dependence splits by these independent classes so cannot be minimal.')
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
if __name__=='__main__':main()
