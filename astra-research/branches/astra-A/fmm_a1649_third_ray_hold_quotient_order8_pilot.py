"""Hold the newly quotiented axis, keep square order 8 on the other two."""
from pathlib import Path
import itertools as it,json,random,collections as co
import sympy as sp
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
p=1009
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(631506+123)
 rec=json.loads(Path('FMM-A1647-independent-double-ray-bilinear-replay.json').read_text())
 D=json.loads(Path('FMM-A1648-third-quotient-native-rank10-rays.json').read_text())
 R=[]
 for J,E in zip(rec,D):
  h,m=J['h'],J['mode'];assert (h,m)==(E['h'],E['m'])
  n=3-h-m;ax=[m,h,n]
  M=[nmod_mat([[int(H.get(tuple((idx,i,j)[ax.index(t)]for t in range(3)),0))%p for j in range(8)]for i in range(9)],p)for idx in range(8)]
  def con(f):return sum((a*m for a,m in zip(f,M)),nmod_mat(9,8,p))
  ell=J['forms']
  d=list(map(int,E['rays'][0]['ray']))
  def rng():return [rr.randrange(-2,3)for _ in range(8)]
  def nullrel(l,r):
    j=next(i for i,z in enumerate(l)if z);r[j]=(r[j]-sum(a*b for a,b in zip(l,r))*pow(l[j],-1,p))%p
    return r
  def witness(r,tr):
    for j in range(tr):
       f,u,v=[nullrel(r,rng())for _ in range(3)]
       P= [[int(i==j) for j in range(8)]+[rr.randint(-2,2)]for i in range(8)]
       F=nmod_mat(P,p);N=F*con(f)
       if not N.det():continue
       G=N.inv();A,B=[F*con(x)*G for x in (u,v)]
       z=(A*B-B*A).rank()
       if z>4:return dict(ray=r,f=f,u=u,v=v,P=P,rank=z)
  hist=co.Counter();hit=[];miss=[]
  sc=[(0,rng())for _ in range(10)]+[(1,nullrel(ell[0],rng()))for _ in range(40)]+[(2,nullrel(ell[1],rng()))for _ in range(40)]+[(3,nullrel(ell[0],nullrel(ell[1],rng())))for _ in range(40)]
  sc+=[(4,d)]
  for q,r in sc:
      if not any(r):continue
      s=witness(r,15 if q<4 else 200)
      hist[q,s['rank']if s else 0]+=1
      if s and len(hit)<20:hit.append(s)
      if not s:miss.append((q,r))
  print(h,m,dict(hist),flush=True)
  R.append(dict(h=h,m=m,hist=[[i,j,v]for (i,j),v in hist.items()],native_ray=d,witnesses=hit,miss=miss))
 with Path('FMM-A1649-third-ray-hold-quotient-order8-pilot.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
