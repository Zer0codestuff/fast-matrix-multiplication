#!/usr/bin/env python3
"""One-escape rank-three endpoints admit at most one exterior rank-two partner."""
from strassen_nested_rank2_outer import *
from itertools import permutations


def count(m,transpose):
    a,b=(m+1)%3,(m+2)%3
    if transpose:a,b=b,a
    P=[(bitcode(t[a]),bitcode(t[b])) for t in F0]
    mat=lambda x,y:sum(y<<(4*k) for k in bits(x))
    D={xor_words(mat(*P[i]) for i in bits(u)):u for u in range(128)};assert len(D)==128
    hist=Counter();groups=defaultdict(list)
    for x,y in permutations(range(1,16),2):
      L=[(u,v) for u,v in product(range(16),repeat=2) if mat(u,x)^mat(v,y) in D]
      k=len(system_cols(u for u,v in L))
      if k<3:continue
      assert len(L)==8 and k==3
      I=frozenset(u for u,v in L);assert len(I)==8
      groups[x,tuple(sorted(I))].append(y)
    examples={}
    for k,V in sorted(groups.items()):
      hist[len(V)]+=1
      if len(V)>1:examples[str(k)]=V
    print(m,transpose,dict(hist),examples,flush=True)
    return {'mode':m,'transpose':transpose,'group_histogram':dict(hist),'groups':[{ 'fixed_outer_right':x,'outer_left_image':I,'different_right':Y} for (x,I),Y in sorted(groups.items())]}
if __name__=='__main__':
    A=[count(m,b) for m in range(3) for b in (False,True)]
    (H/'strassen_nested_rank3_escape.json').write_text(json.dumps(A,separators=(',',':'))+chr(10))
