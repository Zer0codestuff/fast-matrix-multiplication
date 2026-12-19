"""Find a cyclic B-unrestricted correction for the third triangle pivot."""
from itertools import product
from pathlib import Path
from fractions import Fraction as F
from collections import Counter,defaultdict
from sympy import Matrix
import json
from E39_odd_multiaxis_triangle_exact_reduction import *
def fn(self,b,i,j):
 a,c=divmod(b,2);e=dirs.index((i,j));h=self.j in MASK
 return Form({12*a+2*e+(0 if h else c):(-1 if h and c else 1)})
View.entry=fn
def run():
 J=json.load(open(p/'E38-odd-multishear-cubic-pair-identity.json'));D=[]
 for R in J:
  X=[((a,tuple(b),c),w) for (a,b,c),w in R['terms'] if a!='edge']
  V=tuple(R['orientation']);out=[]
  for first,second in product(range(8),repeat=2):
   if first==second:continue
   def pairs(M):
    global MASK
    MASK=M;g,a=X[first];A=parts(g,(0,1,2))[0];g,b=X[second];B=parts(g,(0,1,2))[1]
    return [(g,a0-F(w,a)*A,b0-F(w,b)*B) for i,(g,w) in enumerate(X) if i not in (first,second) for a0,b0,c0 in [parts(g,(0,1,2))]]
   T=pairs((0,1,2));L=[{(i,j):s*v for (i,s),(j,v) in product(a.items(),b.items())} for g,a,b in T];I=sorted(set().union(*L));A=Matrix([[C.get(i,0) for C in L] for i in I]);H,=A.nullspace();C=[(g,H[i]) for i,(g,a,b) in enumerate(T) if g[0]=='cube' and H[i]]
   for pivot,u in C:
    F0=defaultdict(F)
    for (g,a,b),w in zip(pairs((0,2)),H):
     for (i,s),(j,t) in product(a.items(),b.items()):F0[i,j]+=F(w/u)*s*t
    F0={p:w for p,w in F0.items() if w};W=defaultdict(dict)
    for (i,j),w in F0.items():
      ei,ej=dirs[i%12//2],dirs[j%12//2];W[ei,ej][(i//12,j//12*2+j%2)]=w
    stages=[];record=dict(a_pivot=X[first][0],b_pivot=X[second][0],c_pivot=pivot,rows=len(F0),separate_blocks=len(W),nonconsecutive=0,max_blockrank=0,equality=[])
    for (e,f),M in sorted(W.items()):
      record['nonconsecutive']+=int(e[1]!=f[0]);Q=Matrix([[M.get((i,j),0) for j in range(4)] for i in range(2)]);record['max_blockrank']=max(record['max_blockrank'],Q.rank());record['equality'].append((e,f,[[i,j,str(w)] for (i,j),w in M.items()]))
    out.append(record)
  out.sort(key=lambda x:(x['nonconsecutive'],x['max_blockrank'],x['separate_blocks'],x['rows']));D.append(dict(orientation=V,results=out));print(V,'candidates',len(out),'best',out[:1],flush=True)
 (p/'E42-third-cubic-cyclic-residue-search.json').write_text(json.dumps(D,indent=2)+'\n')
if __name__=='__main__':run()
