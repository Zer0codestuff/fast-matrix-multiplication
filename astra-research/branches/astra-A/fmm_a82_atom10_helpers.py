"""One-clean-helper screen for the 10-term integral principal atom, exact F3."""
from fmm_a76_quotient_rank_metric import *
def main():
  import sys
  src,pr,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes())
  ids=next(v['ids'] for v in P['optimal_relaxed_partition'] if v['dirty_size']==10)
  U,A=mk_compact(T,ids)
  K=[Span(x) for x in U]
  assert [len(x.B) for x in K]==[7,7,8]
  hist=Counter();H=[];Z=[];D=[]
  for i,t in enumerate(T):
      f=[primitive(t[k]) for k in range(3)]
      λ=f[0][1]*f[1][1]*f[2][1]
      if λ.denominator!=1:D.append(i);continue
      tag=[k for k in range(3) if any(K[k].rem(f[k][0]))]
      assert tag==[k for k in range(3) if rankp([list(map(int,r)) for r in [*U[k],f[k][0]]],3)>len(U[k])]
      if λ.numerator%3==0:Z.append(i);continue
      hist[tuple(tag)]+=1
      if len(tag)<2:H.append(dict(id=i,outside_modes=tag))
  assert len(T)==len(D)+len(Z)+sum(hist.values())
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,dirty=len(D),vanish_mod3=Z,
      nonzero_outside_hist=[(list(k),v) for k,v in sorted(hist.items())],
      excluded_one_helper_count=sum(v for k,v in hist.items() if len(k)>=2),
      remaining_nonzero_helpers=H),q,indent=2);q.write('\n')
  print(len(T),len(D),len(Z),hist,'remaining',H,flush=True)
if __name__=='__main__':main()
