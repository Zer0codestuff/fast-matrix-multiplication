"""Look for immediate global projection dependencies in four-product Segre exchange neighbors."""
from fmm_a10_four_segre import *
from fmm_a08_two_flip_certificate import oris,ratio,moddict,col,cross
from fmm_a06_quotient_flip import Elim

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('meta',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  S=json.loads(a.meta.read_bytes());folders=a.meta.with_name('FMM-A10-neighbors')
  rankVE={};stats=Counter()
  ranks_all=[2]*4
  for d in S['neighbors']:
     k=d['mode']; t=tuple(d['ids'])
     Y=list(T);_,V=data(folders/d['file'])
     assert all(y==v for i,(y,v) in enumerate(zip(Y,V)) if i not in t)
     stats['neighbors_examined']+=1
     for r in range(3):
       if r==k:continue
       i,j=(r+1)%3,(r+2)%3
       K0=(r,t)
       if K0 not in rankVE:
         rankVE[K0]=Elim([moddict(tensor(x[i],x[j])) for u,x in enumerate(T) if u not in t],P)
       K=rankVE[K0]
       w=[moddict(tensor(V[h][i],V[h][j])) for h in t]
       Z=[K.reduce(z)[0] for z in w]
       ST={}
       stats['projection_updates']+=1
       for u,z in enumerate(Z):
          for v,w0 in ST.items():
             if v in z:K.axpy(z,w0,z[v])
          if not z:
              stats['possibly_dependent_mod_prime']+=1
              # Reorder selected indices last, then exact reduction detects
              # a genuine relation and calculates new coefficient vectors.
              order=[v for v in range(len(V)) if v not in t]+list(t)
              U=[V[j] for j in order]
              cols=col(U,r)
              H=Elim(cols[:len(V)-4])
              for offset,v in enumerate(t):
                 z,cs=H.reduce(cols[len(V)-4+offset],{len(V)-4+offset:F(1)},trace=True)
                 if not z:
                   assert cs
                   p0=next(i0 for i0,x in cs.items() if x)
                   X=[]
                   for j0,row in enumerate(U):
                     if j0==p0:continue
                     row=list(row)
                     if j0 in cs:row[r]=add(row[r],U[p0][r],b=-cs[j0]/cs[p0])
                     if all(any(v) for v in row):X.append(tuple(row))
                   return save(shape,X,T,a.out,dict(meta=d,projection=r,relation={order[j0]:str(z) for j0,z in cs.items()}),dict(stats))
                 key=min(z);f=1/z[key]
                 H.hist[key]=({i0:x*f for i0,x in z.items()},{i0:x*f for i0,x in cs.items()})
              break
          q=min(z);f=pow(z[q],-1,P);ST[q]={i:x*f%P for i,x in z.items()}
     assert time.monotonic()-start<a.seconds
  report=dict(format=shape,old_rank=len(T),new_rank=None,stats=stats,
     scope='Global two-factor dependence in the other two modes after each sampled four-term Segre exchange.')
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(report)
if __name__=='__main__':main()
