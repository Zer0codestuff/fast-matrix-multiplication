"""Denominator-optimal Smith changes after exact rational events and exchanges."""
from fmm_a26_integral_smith_basis import *
from fmm_a10_four_segre import key
from glob import glob

def fresh(T):
    rows=[]
    for t in T:
       X=list(map(primitive,t));q=X[0][1]*X[1][1]*X[2][1]
       if q.denominator!=1:rows.append((tuple(y for y,g in X),q))
       else:rows.append(None)
    return rows

def candidates(T,R):
  orig=Counter(x[1].denominator for x in R if x)
  D=lcm(*orig);e=0
  while D%3==0:D//=3;e+=1
  if D!=1:return None
  if e==0:return []
  D=3**e;G=[]
  for k in range(3):
     i,j=(k+1)%3,(k+2)%3;n,m=len(T[0][i]),len(T[0][j])
     groups=defaultdict(list)
     for r,x in enumerate(R):
       if x:groups[x[0][k]].append(r)
     for _,rr in groups.items():
        w=len(rr)
        if w<2:continue
        cap=[[0]*m for j in range(n)]
        for t in rr:
           v,x=R[t];f=int(x*D)
           for i0,b in enumerate(v[i]):
              if not b:continue
              for j0,c in enumerate(v[j]):
                 if c:cap[i0][j0]+=b*c*f
        profile=rank_parts(cap,3,e)
        if profile[-1]<w:
          G.append(dict(mode=k,ids=rr,old=w,minimum=profile[-1],prefix=profile))
  return G

def rankscore(R):
    D=Counter(x[1].denominator for x in R if x)
    return sum(D.values()),sum(v for d,v in D.items() if d>=9),max(D,default=1)

def best_at(T,start,seconds,d=4):
    R=fresh(T);initial=rankscore(R);best=(initial,T,[]);Q=[(T,R,[])];iters=0
    for _ in range(d):
      W=[]
      for x,r,log in Q:
         if time.monotonic()-start>seconds:break
         G=candidates(x,r)
         if not G:continue
         for g in G:
            y,D=apply(x,g['mode'],g['ids']);z=fresh(y);score=rankscore(z);iters+=1
            L=log+[dict(**g,smith=D)]
            assert score[0]<rankscore(r)[0]
            if score<best[0]:best=(score,y,L)
            W.append((y,z,L))
      if not W:break
      Q=sorted(W,key=lambda z:rankscore(z[1]))[:8]
    return best,iters

def main():
  p=argparse.ArgumentParser()
  p.add_argument('out',type=Path);p.add_argument('inputs',nargs='+')
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();L=sorted({Path(q) for x in a.inputs for q in glob(x)})
  outcomes=[];top=None;best=None;seen=0;iters=0
  for path in L:
     shape,T=data(path);R=fresh(T)
     if candidates(T,R) is None:
       outcomes.append(dict(path=str(path),rejected='other prime denominator'))
       continue
     (score,X,steps),rr=best_at(T,start,a.seconds);iters+=rr
     absmax=max(abs(x) for t in X for v in t for x in v)
     val=(*score,absmax)
     outcomes.append(dict(path=str(path),before=rankscore(R),score=[*score,str(absmax)],steps=steps))
     if top is None or val<top:top=val;best=(path,X,steps)
     seen+=1
     if time.monotonic()-start>a.seconds:break
  path,X,steps=best
  fn=a.out.with_name(a.out.stem+'-scheme.json')
  render(shape,X,fn)
  report=dict(checked=seen,possible=len(L),best=str(path),score=[*top[:-1],str(top[-1])],
             smith_steps=steps,num_alterations=iters,output=str(fn),rows=outcomes)
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(seen,top,path,steps,flush=True)
if __name__=='__main__':main()
