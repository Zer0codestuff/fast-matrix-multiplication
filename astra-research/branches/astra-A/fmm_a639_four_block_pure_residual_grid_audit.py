"""Independent 4^4 audit, after a two-coordinate retraction preserving the residual."""
from collections import Counter
import itertools,json
from fmm_a478_coupled_macro_substitution_closure import rank

C=json.load(open('FMM-A638-four-block-pure-residual-minrank.json'));DOC={}
for case,rows in C.items():
 for v in rows:
  P=v['residual'];S=v['forced'];a,b,c=[x[2] for x in P];assert c==a^b
  for i,j in itertools.combinations(range(6),2):
   def cut(x):return ((x>>i)&1)|(((x>>j)&1)<<1)
   if len({0,cut(a),cut(b),cut(c)})==4:break
  else:raise AssertionError
  def rows(T):
   R=[0]*5
   for u,w,c in T:
    two=(w if c&1 else 0)|((w<<4) if c&2 else 0)
    for i in range(5):
     if u>>i&1:R[i]^=two
   return R
  ctr=Counter(rank(rows([(u,w,cut(c))for u,w,c in P]+[(u,w,x)for (u,w,_),x in zip(S,K)])) for K in itertools.product(range(4),repeat=4))
  assert min(ctr)==3 and sum(ctr.values())==256
  print(case,v['block'],(i,j),sorted(ctr.items()),flush=True)
  DOC.setdefault(case,[]).append(dict(block=v['block'],projection=[i,j],exact_histogram=dict(ctr)))
with open('FMM-A639-four-block-pure-residual-grid-audit.json','x') as out:json.dump(DOC,out,indent=2);out.write('\n')
