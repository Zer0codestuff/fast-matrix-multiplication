"""One pure slice is sufficient per anchor, then quotient in a different
mode, not necessarily by a coloop. Search the exact rational small chart.
"""
from pathlib import Path
import collections as co,itertools as it,functools,json
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
def run(S,I):
 O=[[X[h]for X in S]for h in range(3)]
 P=[pivots(O[h][132:])for h in range(3)]
 T0=tuple(I)
 R=[[residue(O[h][i],P[h])for i in range(132)]for h in range(3)]
 @functools.lru_cache(maxsize=None)
 def dfs(T,K):
    if not T:return ()
    X=[pivots(R[h][i]for i in K[h])for h in range(3)]
    Y=[pivots(O[h][i]for i in K[h])for h in range(3)]
    V=[{i:residue(R[h][i],X[h])for i in T}for h in range(3)]
    W=[{i:residue(O[h][i],Y[h])for i in T}for h in range(3)]
    if not all(W[h][i]for i in T for h in range(3)):return None
    best=None
    for i in T:
       To=tuple(j for j in T if j!=i)
       for h in range(3):
          P0=pivots(V[h][j]for j in To)
          if not residue(V[h][i],P0):continue
          for g in range(3):
             if g==h or not V[g][i]:continue
             K0=list(K);K0[g]=tuple(sorted((*K0[g],i)));K0=tuple(K0)
             w=dfs(To,K0)
             if w is not None:return ((i,h,g),*w)
    return None
 R0=dfs(T0,((),(),()))
 return R0,dfs.cache_info().currsize
def main():
 _,S=read('FMM-A1457-full-r153-core-variant-0.json');assert len(S)==153
 Z=json.loads(Path('FMM-A1702-outer-anchor-joint-matroid-result.json').read_text())
 D=[]
 for g in Z['coverage']:
    U=[];E=co.Counter()
    for x in g['survivors']:
       I=x['support'];w,n=run(S,I);U.append(dict(I=I,walk=w,states=n));E[w is not None]+=1
    print(g['k'],'closed',E[True],'unclosed',E[False],flush=True)
    for x in U:
       if x['walk']is None:print('open',x['I'],x['states'],flush=True)
    D.append(dict(k=g['k'],closed=E[True],open=E[False],cases=U))
 with Path('FMM-A1703-outer-anchor-clean-pin-walk-result.json').open('x')as file:json.dump(D,file,indent=2)
if __name__=='__main__':main()
