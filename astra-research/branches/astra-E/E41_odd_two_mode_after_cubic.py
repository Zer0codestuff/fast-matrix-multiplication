"""Look for new pure-triangle pair moves after all safe edge-shared A moves."""
from pathlib import Path
from itertools import product,permutations
from collections import defaultdict,Counter
from fractions import Fraction as F
import json
from E39_odd_multiaxis_triangle_exact_reduction import parts,pair,reduce
from edge_pair_collision_beam_open import canonical,delta
p=Path(__file__).resolve().parent
def run():
 J=json.load(open(p/'E38-odd-multishear-cubic-pair-identity.json'));sets=[[((a,tuple(b),c),w) for (a,b,c),w in R['terms'] if a!='edge'] for R in J];D=[]
 for mask in ((0,),(0,1),(0,1,2)):
    C={g:parts(g,mask) for X in sets for g,w in X};V=[];best=14
    for i,j in product(range(8),repeat=2):
      S=[]
      for X,t in zip(sets,(i,j)):
        gp,wp=X[t];A0=C[gp][0]
        for k,(g,w) in enumerate(X):
          if k==t:continue
          A,B,F1=C[g];A=A-F(w,wp)*A0
          S.append((F(1),*(tuple(P.get(b,0) for b in range(25)) for P in (A,B,F1))))
      S=canonical(S);T=S;U0=[S];hits=[]
      while U0:
        X=U0.pop(0)
        if len(X)<best:
            best=len(X);V.append(dict(cuts=[sets[0][i][0],sets[1][j][0]],after=len(X),remaining_terms=[[str(w),*r] for w,*r in X]));print('new',mask,(i,j),best,flush=True)
        for k in (1,2):
          for L in pair(X,k):
           for v,a in enumerate(L):
            if a:
              Y=reduce(X,k,v,L);assert not delta(T,Y);hits.append((k,v,len(Y)))
              if len(Y)<len(X) and len(Y)>=10 and Y not in U0:U0.append(Y)
        if len(U0)>256:U0=U0[:256]
      if hits:print('positive',mask,i,j,'hits',len(hits),flush=True)
    D.append(dict(mask=mask,best=best,records=V))
 (p/'E41-odd-two-mode-after-cubic.json').write_text(json.dumps(D,indent=2)+'\n')
if __name__=='__main__':run()
