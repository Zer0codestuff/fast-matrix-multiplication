#!/usr/bin/env python3
"""Match one-relaxed-class balanced q2 profiles against all minimal output strata."""
from strassen_nested_quota2_three_two_one import out_atlas
from strassen_nested_seed49 import *
import argparse

def run(m):
 _,_,_,_,Z=out_atlas(m,with_matrices=True);P=[set() for _ in range(7)];V=[set() for _ in range(7)]
 log=H/f'strassen_nested_universal_quota2_balanced_m{m}.log'
 for l in log.read_text().splitlines():
   if l.startswith('balanced-native-profile '):
      e,*C=map(int,l.split()[1:]);assert len(C)==7
      q=0
      for i,z in enumerate(C):
        if i==e:continue
        for j in range(7):
           if (z>>(3*j))&7:q|=1<<(7*i+j)
      P[e].add(q)
 G=[tuple(xor_words(t[i] for i in bits(u)) for u in range(8)) for t in permutations(range(1,8),3) if len(system_cols(t))==3]
 assert len(G)==168
 for X,B in Z:
   for e in range(7):
      n=(0,1,3,5,7)[len(X[e]).bit_length()]
      if n<2:continue
      for u in range(1,16):
        K=[x for x in range(1,16) if not (x&u).bit_count()%2];E=list(system_cols(K).values());assert len(E)==3
        D={xor_words(E[j] for j in bits(x)):x for x in range(1,8)}
        J=[(i,D[x]) for i,U in enumerate(X) if i!=e for x in U if x in D]
        if min(5,len(J))+n<7:continue
        for g in G:
          q=sum(1<<(7*i+g[x]-1) for i,x in J)
          V[e].add((n,q))
 U=[]
 for i in range(7):
    L=[];ct=Counter()
    for p in P[i]:
        yy=tuple((a,b) for a,b in V[i] if min(5,(p&b).bit_count())+a>=7)
        n=max((min(5,(p&b).bit_count())+a for a,b in V[i]),default=0)
        ct[n]+=1
        if yy:L.append((p,sum(1<<a for a in sorted({a for a,b in yy}))))
    print(m,i,len(P[i]),len(V[i]),'surviving',len(L),'hist',dict(ct),flush=True)
    U.append({'exceptional_leaf':i,'patterns':len(P[i]),'output_scopes':len(V[i]),'hist':ct,'survivors':L})
 (H/f'strassen_nested_quota2_balanced_native_atlas_m{m}.json').write_text(json.dumps(U,separators=(',',':'))+chr(10))
if __name__=='__main__':
 from itertools import permutations
 p=argparse.ArgumentParser();p.add_argument('--mode',type=int,default=0);run(p.parse_args().mode)
