"""One exact F2 residual rules out all odd-unit specializations with <=34 integral correction products."""
import json,itertools
from fmm_a478_coupled_macro_substitution_closure import rank

Q=json.load(open('FMM-A685-full-779-border278-exact-composition.json'));D=(49,63,63)
E=[{}for _ in range(3)]
T={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
def support(V):
 return [j for j,t in enumerate(V)if sum(c for e,c in t)%2]
for a in Q['terms']:
 S=list(map(support,a))
 T.symmetric_difference_update(itertools.product(*S))
for p in T:
 for j in range(3):
  b,c=[k for k in range(3)if k!=j]
  E[j][p[j]]=E[j].get(p[j],0)^(1<<(D[c]*p[b]+p[c]))
R=[rank(list(d.values()))for d in E]
assert max(R)>34
print('one mod2 specialization',len(T),'residual flattening ranks',R)
with open('FMM-A686-border278-odd-unit-specialization-barrier.json','x')as f:
 json.dump(dict(evaluated_terms=278,residual_support=len(T),mod2_flattening_ranks=R,
  universal_scope='Outer and every inner Laurent parameter are 2-adic units with values in Z_(2), without changes to the chosen padded formula; independent inner choices are allowed. Every parameter reduces to 1, hence the residual has the same reduction.',additional_terms_lower=max(R)),f,indent=2);f.write('\n')
