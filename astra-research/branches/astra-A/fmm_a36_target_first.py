"""Pay at most one temporary nonintegral product to activate a specific later Smith improvement."""
from fmm_a35_contact_beam import *
from fmm_a34_force_smith_contact import apply_basis,complete_unit

def order(T):
  D,G=build(T);R=fresh(T);W=[]
  for k,i,rr,e,B,Bm,mask,Z in G:
    O={Z[u][i][0] for u in rr}
    for b,J in D[i].items():
      if b in O or sm(b)&mask!=sm(b):continue
      if not any(R[u] for u in rr) or not any(R[u] for u in J):continue
      if not model(Bm+[tuple((-x)%P for x in b)],True,False):continue
      w=coord(B,b)
      if w is None:continue
      for j in range(len(rr)):
        W.append(([(k,rr,i,b,j)],set(J),i))
  for (k,i,rr,e,B,Bm,b0,_),(g,j,tt,h,C,Cm,c0,_) in combinations(G,2):
    if i!=j or set(rr)&set(tt) or min(e)>=0 or min(h)>=0:continue
    if not b0&c0 or not model(Bm+[tuple((-x)%P for x in b) for b in Cm],True,False):continue
    X=model([tuple(map(F,b)) for b in B]+[tuple(-F(x) for x in c) for c in C])
    for z in X:
      b=primitive(mix([tuple(map(F,v)) for v in B],z[:len(B)]))[0]
      for a,c in product(range(len(rr)),range(len(tt))):
        W.append(([(k,rr,i,b,a),(g,tt,i,b,c)],{tt[c]},i))
  return W

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();sh,T=data(a.input)
  s,e,T,log=done(T);best=(s,e,T,log,None); W=order(T); stats=Counter(proposals=len(W));rows=[]
  for ops,other,side in W:
    if time.monotonic()-start>a.seconds:break
    for use_optimal in (False,True):
      V=T;log=[]
      try:
        for k,r,i,b,j in ops:
           V,U=force_general(V,k,r,i,b,j,optimal=use_optimal);log.append(dict(mode=k,ids=r,side=i,column=j,basis=U))
      except (AssertionError,StopIteration):
        if not use_optimal:raise
        continue
      stats['forced']+=1
      q,R0=score(V)
      if q[0]>s[0]+1 or q[1]>s[1]+2 or q[2]>500:continue
      stats['paid_within_limits']+=1
      X=set(ops[0][1][ops[0][-1]] for _ in (0,))
      for v in full_candidates(V):
        C=set(v['ids'])
        if v['mode']!=side or not C&X or not C&other:continue
        X0,M=apply(V,v['mode'],v['ids'])
        n,e,U,O=done(X0)
        step=dict(contact=log,was_optimal=use_optimal,intermediate=[q[0],q[1],str(q[2])],
                  target=dict(**v,smith=M),after=[n[0],n[1],str(n[2])])
        rows.append(step);stats['target_activated']+=1
        if n<best[0]:best=n,e,U,O,step;print('improved',step,flush=True)
  s,e,U,L0,B=best
  f=a.out.with_name(a.out.stem+'-scheme.json');render(sh,U,f)
  rep=dict(format=sh,rank=len(T),best=[s[0],s[1],str(s[2])],denominators=e,lineage=L0,winning_contact=B,stats=stats,cases=rows)
  with a.out.open('x') as q:json.dump(rep,q,indent=2);q.write('\n')
  print(stats,rep['best'],B,flush=True)
if __name__=='__main__':main()
