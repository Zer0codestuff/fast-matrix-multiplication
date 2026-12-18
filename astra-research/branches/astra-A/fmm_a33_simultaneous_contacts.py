"""Simultaneous rank-two Smith contacts not tied to an already present factor."""
from fmm_a32_force_rank2_contact import *
from itertools import product,combinations

def done(T):
  S,L=score(T);G=[]
  for _ in range(10):
     O=full_candidates(T)
     if not O:break
     g=O[0];T,X=apply(T,g['mode'],g['ids']);G.append(dict(**g,smith=X))
  D,Q=score(T);return D,Q,T,G

def hit(e,w):
  j=[a for a,x in enumerate(e) if x==max(y-v3(u) for y,u in zip(e,w)) and v3(w[a])==0]
  return j

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  S,D,V,G=done(T);best=(S,D,V,G,None)
  Z=[list(map(primitive,t)) for t in V];base=V
  F0=[defaultdict(list) for _ in range(3)]
  for i,t in enumerate(Z):
     for k in range(3):F0[k][t[k][0]].append(i)
  D0=[];stats=Counter()
  for k in range(3):
     for _,rr in F0[k].items():
       if len(rr)!=2:continue
       for side in range(3):
          if side==k:continue
          e,B,C,_,_=block(base,k,rr,side)
          D0.append((k,side,rr,e,B,[tuple(x%P for x in b) for b in B],gm(B)))
  R=[]
  for (k,i,rr,e,B,Bm,b0),(g,j,tt,h,C,Cm,c0) in combinations(D0,2):
     if i!=j or set(rr)&set(tt) or min(e)>=0 or min(h)>=0:continue
     stats['eligible_pairs']+=1
     if not b0&c0:continue
     X=model(Bm+[tuple((-x)%P for x in y) for y in Cm],True,False)
     if not X:continue
     W=model([tuple(map(F,v)) for v in B]+[tuple(-F(x) for x in v) for v in C])
     if not W:continue
     stats['exact_span_intersections']+=1
     if len(W)==1: directions=[W[0]]
     else:directions=[tuple(w) for w in W]+[add(W[0],W[1],b=c) for c in (-3,-2,-1,1,2,3)]
     for z in directions:
        b=primitive(mix([tuple(map(F,v)) for v in B],z[:2]))[0]
        u,v=coord(B,b),coord(C,b)
        I,J=hit(e,u),hit(h,v)
        for a0,b0 in product(I,J):
           if e[a0]>=0 or h[b0]>=0:continue
           stats['dual_fractional_admissible_contacts']+=1
           Y,U=force(base,k,rr,i,b,a0);Y,V=force(Y,g,tt,j,b,b0)
           init,_=score(Y);assert init[:2]==S[:2]
           sc,den,X,st=done(Y)
           info=dict(side=i,fixed_modes=[k,g],groups=[rr,tt],contact=list(b),assignment=[a0,b0],
                     exponents=[e[a0],h[b0]],basis=[U,V],steps=st,outcome=[sc[0],sc[1],str(sc[2])])
           R.append(info)
           if sc<best[0]:best=sc,den,X,st,info
     assert time.monotonic()-start<a.seconds
  sc,den,X,steps,contact=best
  fn=a.out.with_name(a.out.stem+'-scheme.json');render(shape,X,fn)
  ans=dict(format=shape,rank=len(T),baseline=[S[0],S[1],str(S[2])],best=[sc[0],sc[1],str(sc[2])],denominators=den,
            active_contact=contact,stats=stats,cases=R)
  with a.out.open('x') as q:json.dump(ans,q,indent=2);q.write('\n')
  print(stats,ans['best'],contact,flush=True)
if __name__=='__main__':main()
