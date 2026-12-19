#!/usr/bin/env python3
"""Independent exact census of binary optimal decompositions of 2x2 multiplication."""
from strassen_nested_seed49 import *
from strassen_nested_7_n13_additivity import quotient_replay,flatten,add,mod
import argparse

def run():
 T=[tuple(map(bitcode,t)) for t in F0];shape0=[4]*3
 assert quotient_replay(T,6)['contains_target'] is None
 W=flatten(T,shape0);B={}
 for x in W:assert add(B,x)
 mat=lambda a,b:sum(b<<(4*j) for j in bits(a))
 D=defaultdict(list);R={}
 for a,b in product(range(1,16),repeat=2):
   x=mat(a,b);D[mod(B,x)].append(x);R[x]=(a,b)
 L=sorted(x for x in D if x);K=set();N={};ct=Counter()
 for a,b,c in combinations(L,3):
    if c==a^b:continue
    V=tuple(sorted((a,b,c,a^b,a^c,b^c,a^b^c)))
    if V in K:continue
    K.add(V);U=[*D[0]]
    for x in V:U.extend(D.get(x,()))
    if len(U)<7:continue
    ct['capacity']+=1
    E={}
    for x in U:add(E,x)
    if len(E)!=7 or any(mod(E,x) for x in W):continue
    ct['rank_capacity']+=1
    for V0 in combinations(U,7):
      H0=system_cols(V0)
      if len(H0)!=7:continue
      C=[]
      Q={}
      for j,x in enumerate(V0):
        q=1<<j
        while x:
          h=x.bit_length()-1
          if h not in Q:Q[h]=(x,q);break
          u,v=Q[h];x^=u;q^=v
        assert x
      for s in W:
        q=0
        while s:
          u,v=Q[s.bit_length()-1];s^=u;q^=v
        C.append(q)
      dec=[]
      for j,x in enumerate(V0):
        c=sum(1<<l for l,w in enumerate(C) if w>>j&1);assert c
        dec.append((c,*R[x]))
      assert xor_words(rank1(*x,shape0) for x in dec)==xor_words(rank1(*x,shape0) for x in T)
      z=tuple(sorted(dec));assert z not in N;N[z]=True
 groups=[{(t[1],t[2]) for t in Z} for Z in N]
 overlaps=Counter(len(A&B) for A,B in combinations(groups,2));assert len(N)==36 and overlaps=={0:468,2:162}
 iso={tuple(sorted(tuple(bitcode(transform(x,t,m)) for m,x in enumerate(u)) for u in F0_CONST)) for t in product(G,repeat=3)}
 assert set(N)==iso
 print(len(K),dict(ct),len(N),dict(overlaps),flush=True)
 (H/'strassen_rank7_full_fano.json').write_text(json.dumps({'spaces':len(K),'counts':ct,'decompositions':sorted(N),'distinct_pair_overlap':overlaps},separators=(',',':'))+chr(10))
if __name__=='__main__':
 F0_CONST=F0;run()
