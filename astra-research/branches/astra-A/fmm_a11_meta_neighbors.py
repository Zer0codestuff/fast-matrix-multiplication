"""One rational rank-reducing flip after a four-product Segre exchange, retaining its original projection."""
from fmm_a10_four_segre import *
from fmm_a08_two_flip_certificate import oris,ratio,moddict,col,cross
from fmm_a06_quotient_flip import Elim,candidate_exact

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('meta',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  S=json.loads(a.meta.read_bytes());folders=a.meta.with_name('FMM-A10-neighbors')
  rankVE={};stats=Counter()
  for d in S['neighbors']:
     k=d['mode']; t=tuple(d['ids'])
     if k not in rankVE:rankVE[k]=Elim([moddict(v) for v in col(T,k)],P)
     K=rankVE[k];Y=list(T);_,V=data(folders/d['file'])
     # The local exchange changes only the four selected terms; original
     # projected span is identical. Reuse its exact finite-field quotient.
     assert all(y==v for i,(y,v) in enumerate(zip(Y,V)) if i not in t)
     stats['neighbors_examined']+=1
     D=targets(V);J=set(t)
     for p,q in oris(D,k):
       if p not in J and q not in J:continue
       stats['new_pair_queries']+=1
       z=cross(V,k,p,q);w=K.reduce(moddict(z))[0]
       if not w:
         stats['zero_modular']+=1
         sol,ans=candidate_exact(V,k,(0,),None,dict(B=col(V,k),K=None,vs=[(p,q,ratio(V,k,p,q),z)]))
         if sol:stats['zero_exact']+=1
         if ans:
           C,cert=ans
           return save(shape,C,T,a.out,dict(meta=d,**cert),dict(stats))
     assert time.monotonic()-start<a.seconds
  report=dict(format=shape,old_rank=len(T),new_rank=None,stats=stats,
     scope='All one-flip global pair dependencies along the preserved projection for each sampled meta-neighbor.')
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(report)
if __name__=='__main__':main()
