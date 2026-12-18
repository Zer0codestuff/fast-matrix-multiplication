"""Count all two-helper sets not excluded by the verified one-helper theorem and disjoint substitution."""
from fmm_a82_atom10_helpers import *
def main():
  import sys
  src,pr,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes())
  ids=next(v['ids'] for v in P['optimal_relaxed_partition'] if v['dirty_size']==10)
  U,A=mk_compact(T,ids);K=[Span(x) for x in U]
  C=[];hold=[];ct=Counter()
  for i,t in enumerate(T):
      f=[primitive(t[k]) for k in range(3)];c=f[0][1]*f[1][1]*f[2][1]
      if c.denominator!=1:continue
      assert c.numerator%3
      x=tuple(canon(K[k].rem(f[k][0]),3) for k in range(3))
      C.append((i,x,tuple(map(any,x))))
  for (i,u,p),(j,v,q) in combinations(C,2):
      em=[k for k in range(3) if p[k] and u[k]!=v[k]]
      fm=[k for k in range(3) if q[k] and u[k]!=v[k]]
      ct[len(em),len(fm)]+=1
      if max(len(em),len(fm))<2:hold.append(dict(pair=[i,j],remaining_modes=[em,fm]))
  total=sum(ct.values());assert total==comb(len(C),2) if 'comb' in globals() else total==len(C)*(len(C)-1)//2
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,clean=len(C),total=total,open=len(hold),closed=total-len(hold),
     conditional_on='A82,A85,A86 establish rank_F3(T+H)>=12 for every old clean H',
     histogram=[(i,j,n) for (i,j),n in sorted(ct.items())],open_pairs=hold),q,indent=2);q.write('\n')
  print(len(C),total,len(hold),ct,flush=True)
if __name__=='__main__':main()
