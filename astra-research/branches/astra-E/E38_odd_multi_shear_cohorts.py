"""Find translation-invariant A/C zero cohorts, and isolate two-cut synergies."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations
import sys,json,gzip
from merge_weighted_pairs_exact import load,read
def run(path,which):
 tags=json.load(open(str(path).removesuffix('.txt.gz')+'-tags.json'));tags=[(k,tuple(v),r) for k,v,r in tags]
 with gzip.open(path,'rt') as f:
    S,n=load(f);S=list(map(int,S));T=[read(L) for L in f]
 d=S[0]//2;A=[];synergy={}
 for z in range(1,3):
  for Y in combinations(which,z):
    cols={d+j for j in Y};C0={}
    for i,(_,V) in enumerate(T):
      X,_,Y0=V;g=defaultdict(int)
      hitA=all(k//S[1] in (cols|{d}) for k,c in X)
      if hitA:
        for j,c in X:g[j%S[1]]+=c
        hitA=not any(g.values())
      hitC=all(k%S[0] in cols for k,c in Y0)
      if hitA or hitC:C0[tags[i]]=tuple(j for j,w in ((0,hitA),(2,hitC)) if w)
    A.append((Y,C0))
    if z>1:
      old=set.union(*(set(V) for J,V in A if len(J)==1 and set(J)<=set(Y)));new={k:v for k,v in C0.items() if k not in old};synergy[Y]=new
    print('d',d,'cuts',Y,'dead',len(C0),'synergies',([(k,v) for k,v in new.items()] if z>1 else None),flush=True)
 M={(1,y[0]):[[k,v] for k,v in sorted(C.items())] for y,C in A if len(y)==1};M.update({(2,*k):[[g,v] for g,v in V.items()] for k,V in synergy.items()})
 Path('E38-odd-multi-shear-cohorts-n'+str(2*d+1)+'.json').write_text(json.dumps([[k,v] for k,v in M.items()],indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))
