"""Find the second leg's two exact relations per selected triple in a physical witness."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as F
from collections import defaultdict
from flint import fmpq_mat
import sys,json,gzip
from merge_weighted_pairs_exact import load,read
p=Path(__file__).resolve().parent
def run(path,cut):
 tags=[(k,tuple(v),r) for k,v,r in json.load(open(str(path).removesuffix('.txt.gz')+'-tags.json'))]
 with gzip.open(path,'rt') as s:shape,n=load(s);R=[read(L) for L in s]
 def canon(g):k,v,r=g;return (k,min(v[i:]+v[:i] for i in range(3)),r) if k=='cube' else g
 I={canon(v):i for i,v in enumerate(tags)};assert len(I)==n
 J=json.load(open(p/'E41-odd-double-shear-two-mode-cubic-identity.json'));Z=[]
 for V in combinations(cut,3):
   for j in J:
      tr=lambda g:canon((g[0],tuple(V[x] for x in g[1]),g[2]))
      S=[Q for Q in j['after'] if tr(Q['first_pivot']) not in I];assert len(S)==1,(V,j['orientation'])
      T=[I[tr(g)] for g,w in S[0]['remaining_relation']]
      Q=[{(i,k):c*d for (i,c),(k,d) in product(R[h][1][0],R[h][1][2])} for h in T]
      Y=sorted(set().union(*Q));A=fmpq_mat([[D.get(r,0) for D in Q] for r in Y]);B,r=A.rref();assert r==len(T)-1
      piv=[next(k for k in range(len(T)) if B[h,k]) for h in range(r)];last,=set(range(len(T)))-set(piv);w={last:F(1)}
      u=lambda q:F(int(q.numerator),int(q.denominator))
      for i,k in enumerate(piv):w[k]=-u(B[i,last])
      assert all(not sum(D.get(r,0)*w[i] for i,D in enumerate(Q)) for r in Y)
      Z.append(dict(source_pivot=T[last],source_tag=tags[T[last]],expanded=[[T[i],str(c)] for i,c in sorted(w.items()) if c],full_pair_rows=len(Y),violations=0,modular_support=len(Z)))
 (p/(Path(path).name.removesuffix('.txt.gz')+'-E41-second-cubic-specialized-pairs.json')).write_text(json.dumps(Z,indent=2)+'\n');print(shape,len(Z),sum(Q['full_pair_rows'] for Q in Z),flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))
