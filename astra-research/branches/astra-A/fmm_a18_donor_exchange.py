"""Use alternate exact schemes as donors of rank-one points to a fixed projected span."""
from fmm_a10_four_segre import *
from fmm_a06_quotient_flip import Elim,canon_mod
from fmm_a08_two_flip_certificate import moddict,col,cross
from glob import glob

def compact(v):
    f=next(x for x in v if x)
    return sc(v,1/f)

def source(shape,s,d):
    if s==shape:return d
    for flip in (False,True):
      for q in range(3):
        m,n,p=s[q:]+s[:q]
        Z=[t[q:]+t[:q] for t in d]
        if flip:
          def trans(v,a,b):return tuple(v[i*b+j] for j in range(b) for i in range(a))
          Z=[(trans(w,p,m),trans(v,n,p),trans(u,m,n)) for u,v,w in Z]
          n,p=p,n
        if (m,n,p)==shape:return Z
    raise ValueError(f'Scheme {s} not same dimensions as {shape}')

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path);p.add_argument('donors',nargs='+')
  p.add_argument('--neighbors',type=Path);p.add_argument('--cross',action='store_true');p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  paths=sorted({Path(b) for x in a.donors for b in glob(x)})
  D=[]
  for x in paths:
     s,y=data(x);D.append((x.name,source(shape,s,y)))
  assert D
  result=[];ss=set();counts=Counter()
  if a.neighbors:a.neighbors.mkdir(exist_ok=True)
  for k in range(3):
     i,j=(k+1)%3,(k+2)%3
     B=col(T,k);proj=Elim([moddict(x) for x in B],P);Ex=None
     points={(compact(t[i]),compact(t[j])) for t in T}
     seen=set()
     for name,U in D:
       B0={compact(t[i]) for t in U};C0={compact(t[j]) for t in U}
       Y=((compact(t[i]),compact(t[j])) for t in U) if not a.cross else product(sorted(B0),sorted(C0))
       for b,c in Y:
          if (b,c) in seen or (b,c) in points:continue
          seen.add((b,c));counts['nontrivial_donor_points_tested']+=1
          z=tensor(b,c);pnt=moddict(z)
          if proj.reduce(pnt)[0]:continue
          counts['modular_membership_candidates']+=1
          if Ex is None:Ex=Elim(B)
          n,cs=Ex.reduce(z,trace=True)
          if n:continue
          g={i0:-v for i0,v in cs.items()}
          if len(g)<2:continue
          counts['exact_membership_candidates']+=1
          spe=[(u,str(v)) for u,v in sorted(g.items())]
          for p0 in g:
             Y=list(T);h=T[p0][k]
             for x,u in g.items():
                t=list(Y[x])
                if x==p0:t[k]=sc(h,1/g[p0]);t[i]=b;t[j]=c
                else:t[k]=add(t[k],h,b=-u/g[p0])
                Y[x]=tuple(t)
             if any(not all(any(w) for w in Y[x]) for x in g):
                Z=[t for t in Y if all(any(v) for v in t)]
             else:Z=facts(Y,tuple(g))
             hit=dict(mode=k,source=name,pivot=p0,coordinates=spe)
             if Z:return save(shape,Z,T,a.out,hit,dict(counts))
             counts['replaced_bases']+=1
             if a.neighbors and len(result)<128:
               h0=key(Y)
               if h0 in ss:continue
               ss.add(h0);f=a.neighbors/f'neighbor-{len(ss):03}.json'
               render(shape,Y,f)
               result.append(dict(**hit,file=f.name))
          assert time.monotonic()-start<a.seconds
       assert time.monotonic()-start<a.seconds
  report=dict(format=shape,old_rank=len(T),new_rank=None,cross=a.cross,stats=counts,neighbors=result,
              sources=[p.name for p in paths])
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(report)
if __name__=='__main__':main()
