"""Small exact beam of denominator-preserving forced contacts, with Smith descents."""
from fmm_a34_force_smith_contact import *
from fmm_a33_simultaneous_contacts import done
from fmm_a04_bfs import key
from itertools import product

def build(T):
  D=[defaultdict(list) for _ in range(3)]
  Z=[list(map(primitive,t)) for t in T]
  for i,t in enumerate(Z):
    for k in range(3):D[k][t[k][0]].append(i)
  G=[]
  for k in range(3):
    for _,rr in D[k].items():
       if len(rr)<2:continue
       for side in range(3):
          if side==k:continue
          E,B,C,DD,GG=block(T,k,rr,side)
          G.append((k,side,rr,E,B,[tuple(x%P for x in b) for b in B],gm(B),Z))
  return D,G

def elig(e,w):
   p0=max(x-v3(u) for x,u in zip(e,w))
   if not any(x==p0 and v3(u)==0 for x,u in zip(e,w)):return []
   return [i for i,x in enumerate(e) if x==p0]

def gen(T,twomove):
  R=fresh(T);D,G=build(T);L=[]
  for k,side,rr,e,B,Bm,mask,Z in G:
    O={Z[u][side][0] for u in rr}
    for b,J in D[side].items():
      if b in O or sm(b)&mask!=sm(b):continue
      if not any(R[u] for u in rr+J):continue
      if not model(Bm+[tuple((-x)%P for x in b)],True,False):continue
      w=coord(B,b)
      if w is None:continue
      for j in elig(e,w):
        L.append((int(e[j]<0)+sum(bool(R[u]) for u in J),[(k,rr,side,b,j)],J))
  if twomove:
    for (k,i,rr,e,B,Bm,b0,_),(g,j,tt,h,C,Cm,c0,_) in combinations(G,2):
      if i!=j or set(rr)&set(tt) or min(e)>=0 or min(h)>=0:continue
      if not b0&c0 or not model(Bm+[tuple((-x)%P for x in b) for b in Cm],True,False):continue
      W=model([tuple(map(F,b)) for b in B]+[tuple(-F(x) for x in c) for c in C])
      for z in W:
        b=primitive(mix([tuple(map(F,v)) for v in B],z[:len(B)]))[0]
        u,v=coord(B,b),coord(C,b)
        for a,b0 in product(elig(e,u),elig(h,v)):
          L.append((int(e[a]<0)+int(h[b0]<0),[(k,rr,i,b,a),(g,tt,i,b,b0)],[]))
  return sorted(L,key=lambda row:(-row[0],len(row[1])))

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);p.add_argument('--depth',type=int,default=3);a=p.parse_args()
  start=time.monotonic();sh,T=data(a.input)
  s,e,T,log=done(T);B=(s,e,T,log);Q=[(s,T,log)];seen={key(T)};L=[]
  for d in range(a.depth):
    C=Counter();X=[]
    for _,V,path in Q:
      if time.monotonic()-start>a.seconds:break
      N=gen(V,d<2);C['neutral_contact_proposals']+=len(N)
      for points,ops,external in N[:36]:
        if time.monotonic()-start>a.seconds:break
        W=V;C0=[]
        for k,r,side,b,j in ops:
           W,P0=force_general(W,k,r,side,b,j);C0.append(dict(mode=k,ids=r,side=side,column=j,basis=P0))
        v=key(W)
        if v in seen:continue
        n,e,U,O=done(W)
        seen.add(v);seen.add(key(U));C['new_rebased_candidates']+=1
        H=path+[dict(contact=C0,local_smith=O,score=[n[0],n[1],str(n[2])])]
        if n<B[0]:B=(n,e,U,H);print('improved',n,H[-1],flush=True)
        X.append((n,U,H))
    print(d+1,C,flush=True);L.append(dict(C))
    if not X:break
    Q=sorted(X,key=lambda z:z[0])[:5]
  s,e,U,L0=B
  f=a.out.with_name(a.out.stem+'-scheme.json');render(sh,U,f)
  rep=dict(format=sh,rank=len(T),best=[s[0],s[1],str(s[2])],denominators=e,lineage=L0,rounds=L,
           work='exact Z[1/3] contact forcing; bounded beam, not a proof of optimality')
  with a.out.open('x') as q:json.dump(rep,q,indent=2);q.write('\n')
  print(rep)
if __name__=='__main__':main()
