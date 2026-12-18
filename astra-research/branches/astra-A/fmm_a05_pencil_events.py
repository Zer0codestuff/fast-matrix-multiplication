"""One moving column per role. Enumerate exceptional rational alignments in projected group spans."""
from fmm_a03_targeted_flips import *

def sparse(x):return {i:t for i,t in enumerate(x) if t}

def sub(v,w,g):
    for i,x in w.items():
      y=v.get(i,0)-g*x
      if y:v[i]=y
      elif i in v:del v[i]

def affine_residual(cols,x,y):
    # Sparse fraction elimination in the fixed span; only the quotient of
    # the affine column is relevant, not a basis of its full matrix.
    piv={}
    def clean(z):
       for i,w in piv.items():
         if i in z:sub(z,w,z[i])
       return z
    for v in cols:
      z=clean(sparse(v))
      if z:
        j=min(z);g=z[j];piv[j]={i:t/g for i,t in z.items()}
    w=clean(sparse(x));z=clean(sparse(y))
    if not z:return None # constant, incl. the "always" case
    u=next(iter(z))
    lam=-w.get(u,0)/z[u]
    if not lam:return None
    if all(w.get(j,0)+lam*z.get(j,0)==0 for j in w.keys()|z.keys()):return lam

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  all_ev,S=inspect(T); known=defaultdict(set)
  for k,u,v,x in all_ev:known[k,u,v].add(x)
  D=targets(T); hits=[];stats=Counter();complete=True
  for k,groups in enumerate(D):
    i,j=(k+1)%3,(k+2)%3
    for F0,_,rows,_ in groups:
      for p,q in combinations(rows,2):
        for u,v in [(p,q),(q,p)]:
          if time.monotonic()-start>a.seconds:complete=False;break
          existing=known[k,u,v]
          lam=next(F(c) for c in range(1,len(existing)+2) if c not in existing)
          V=flipped(T,k,u,v,lam)
          # Use λ=0 and λ=1 before rescaling; the two changing factors
          # are linear in λ in different roles.
          V0=flipped(T,k,u,v,F(0));V1=flipped(T,k,u,v,F(1))
          G=targets(V)
          stats['oriented_flips_examined']+=1
          events=set()
          for role,w in [(i,u),(j,v)]:
            dx=V0[w][role]; dy=add(V1[w][role],dx,b=-1)
            sets=[(g,frozenset(ids)) for g,hs in enumerate(G) for _,_,ids,_ in hs]
            active=[(g,A) for g,A in sets if w in A]
            # Each variable group is one set per role; complement fixed
            # groups are admissible pair partners, with overlap assigned
            # to either side as in A02.
            jobs=set()
            for g,A in active:
              if len(A)>1:jobs.add(A)
              for h,B in sets:
                if w in B or (g!=h and (len(A)<2 or len(B)<2)):continue
                if len(A|B)<3:continue # collisions between two singletons already A03
                jobs.add(A|B)
            # If w belongs to both groups it is assigned to exactly one;
            # the concatenation rank sees w once, so those jobs also need
            # testing across different group modes.
            for (g,A),(h,B) in combinations(active,2):
              if len(A|B)>=3:jobs.add(A|B)
            for U in jobs:
              stats['quotient_tests']+=1
              cols=[V0[s][role] for s in sorted(U-{w})]
              lamx=affine_residual(cols,dx,dy)
              if lamx is not None:events.add(lamx)
          stats['exceptional_rational_values']+=len(events)
          extra=sorted(events-existing)
          stats['new_noncollision_parameters']+=len(extra)
          if extra:hits.append(dict(mode=k,p=u,q=v,params=[str(x) for x in extra]))
        if not complete:break
      if not complete:break
    if not complete:break
  report=dict(format=shape,rank=len(T),complete=complete,stats=stats,candidates=hits,
        scope='isolated rank events for projected pair groups before extraction; not a rank-drop oracle')
  with a.output.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(report)
if __name__=='__main__':main()
