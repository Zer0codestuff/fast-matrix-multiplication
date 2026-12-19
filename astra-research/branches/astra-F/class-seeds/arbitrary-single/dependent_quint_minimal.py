#!/usr/bin/env python3
"""Minimal five-dyad decompositions of the exceptional no-full five-removal tensors."""
from dependent_codim1_axis_bucket import *
def gen(T):
 n=4;r=5;L=1<<n
 def mat(a,b):return sum(b<<(n*i) for i in bits(a))
 D={mat(a,b):(a,b) for a,b in product(range(1,L),repeat=2)}
 T1=[xor_words(mat(a,b) for a,b,c in T if c>>j&1) for j in range(n)]
 W=system_cols(T1);assert len(W)==n
 def quo(v):
    for k in sorted(W,reverse=True):
        if v>>k&1:v^=W[k]
    return v
 G=defaultdict(list)
 for x in D:G[quo(x)].append(x)
 P=[]
 for q,V in G.items():
    if not q:continue
    for U in combinations(G[0]+V,r):
      E={}
      for i,x in enumerate(U):
        f=1<<i
        while x:
            k=x.bit_length()-1
            if k not in E:E[k]=(x,f);break
            y,z=E[k];x^=y;f^=z
      if len(E)!=r:continue
      C=[0]*r;good=True
      for j,x in enumerate(T1):
        z=0
        while x:
            k=x.bit_length()-1
            if k not in E:break
            y,u=E[k];x^=y;z^=u
        if x:good=False;break
        for i in bits(z):C[i]|=1<<j
      if good and all(C):P.append(tuple(sorted((*D[u],c) for u,c in zip(U,C))))
    return set(P)
if __name__=='__main__':
    A=[]
    for i,Z in enumerate(json.loads((H/'seed_removed_5_types.json').read_text())):
        if max(Z['rank_type'])>=5:continue
        T=Z['terms'];R=gen(T)
        assert tuple(sorted(map(tuple,T))) in R
        print(i,'rank5 decompositions',len(R),flush=True)
        A.append({'type':i,'solutions':sorted(R)})
    (H/'dependent_quint_minimal.json').write_text(json.dumps(A,separators=(',',':'))+'\n')
