"""Rigidity without parameter sampling for rank-one exchanges by a correction-envelope rank bound."""
from fmm_a10_four_segre import *
from fmm_a06_quotient_flip import Elim
from fmm_a08_two_flip_certificate import moddict,col

def add_rank(K,zs):
    e={};r=0
    for z in zs:
      v=K.reduce(moddict(z))[0]
      for i,w in e.items():
        if i in v:K.axpy(v,w,v[i])
      if not v:continue
      i=min(v);u=pow(v[i],-1,P);e[i]={j:x*u%P for j,x in v.items()};r+=1
    return r

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('meta',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  S=json.loads(a.meta.read_bytes()); old={}; omitted={}
  rows=[];stats=Counter()
  for d in S['supports']:
    k=d['mode']; ids=tuple(d['ids'])
    for r in range(3):
      if r==k:continue
      i=(r+1)%3;j=(r+2)%3;side=({i,j}-{k}).pop()
      if r not in old:old[r]=Elim([moddict(x) for x in col(T,r)],P)
      K=old[r];dim=abrank([T[p][side] for p in ids])[0]
      for idx,p in enumerate(ids):
        diffs=[(tensor(T[p][k],T[s][side]) if i==k else tensor(T[s][side],T[p][k])) for s in ids]
        extra=add_rank(K,diffs)
        assert extra<dim
        if extra==dim-1:
          stats['all_parameters_excluded_by_small_intersection']+=1
          e0=dim; why='E intersect D equals pivot line'
        else:
          if (r,ids) not in omitted:
             omitted[r,ids]=Elim([moddict(u) for j,u in enumerate(col(T,r)) if j not in ids],P)
          K0=omitted[r,ids]; e0=add_rank(K0,diffs)
          if e0==extra+1:why='nonpivot independence modulo correction envelope; new pivot must lie in static exceptional fiber'
          else:why='nonpivot quotient has residual kernel, symbolic analysis required'
          stats[why]+=1
        rows.append(dict(mode=k,ids=ids,pivot=p,projection=r,correction_dim=dim,
                         added_to_full_basis=extra,added_to_unchanged_columns=e0,result=why))
      assert time.monotonic()-start<a.seconds
  print(stats)
  report=dict(format=shape,old_rank=len(T),prime=P,stats=stats,rows=rows,
     scope='All parameters, for tests with certified correction-envelope intersection of dimension one; no claim in other cases.')
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
if __name__=='__main__':main()
