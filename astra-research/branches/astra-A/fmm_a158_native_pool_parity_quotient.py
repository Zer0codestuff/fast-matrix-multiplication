"""Which priced columns can participate in any integral recombination?"""
from fmm_a156_pool_lp_dual import *

class B2:
 def __init__(self):self.R={}
 def reduce(self,x):
    while x:
       q=x&-x;k=q.bit_length()-1
       if k not in self.R:break
       x^=self.R[k]
    return x
 def add(self,x):
    q=self.reduce(x)
    if not q:return False
    self.R[(q&-q).bit_length()-1]=q;return True
 def rem(self,x):
    # All pivot coordinates must be eliminated, including after a free one.
    piv=self.R
    while x:
      break
    for j,w in piv.items():
       if x>>j&1:x^=w
    return x
def exact_rem(old,x):
    y=0
    while x:
        w=x&-x;j=w.bit_length()-1
        if j in old.R:x^=old.R[j]
        else:y|=w;x^=w
    return y
def bcol(t,sh):
    v=0
    for i,c in sp(t,sh):
        if c%2:v|=1<<i
    return v
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('priced',type=Path);p.add_argument('output',type=Path);p.add_argument('inputs',nargs='+',type=Path);a=p.parse_args()
  T=[srcdata(x) for x in a.inputs];sh=T[0][0];assert all(h==sh for h,w in T)
  S=[ pack(w) for h,w in T];pool=set.union(*S);P=json.loads(a.priced.read_bytes())
  old=B2();R=[]
  for t,_ in sorted(pool):old.add(bcol(t,sh))
  cand=[]
  for r in P['results']:
      for v,s,_ in r.get('inserted',[]):
          q=(tuple(tuple(u) for u in v),s)
          if (q,0) not in pool:cand.append(q);pool.add((q,0))
  K={};support=0;deps=[];last=[]
  for i,t in enumerate(cand):
     x=exact_rem(old,bcol(t,sh));e=1<<i;last.append(x)
     while x:
        p0=x&-x;j=p0.bit_length()-1
        if j not in K:K[j]=(x,e);break
        u,w=K[j];x^=u;e^=w
     else:
        support|=e
        v=[j for j in range(len(cand)) if e>>j&1]
        q=0
        for j in v:q^=last[j]
        assert q==0
        deps.append(v)
  active=[j for j in range(len(cand)) if support>>j&1]
  assert len(cand)-len(K)==len(deps)
  out=dict(format=sh,old_pool_size=len(pool)-len(cand),old_mod2_rank=len(old.R),new=len(cand),new_quotient_rank=len(K),
      new_columns_that_can_be_used_mod2=len(active),blocked=len(cand)-len(active),active_indices=active,
      nullity=len(deps),exact_new_quotient_dependencies=deps,
      scope='Any integral recombination uses a subset of new columns with zero syndrome in the old binary column quotient. Columns outside the support of that kernel cannot be used at all.')
  with a.output.open('x') as q:json.dump(out,q,indent=2);q.write('\n')
  print({k:v if k not in ('active_indices','exact_new_quotient_dependencies') else len(v) for k,v in out.items()},flush=True)
if __name__=='__main__':main()
