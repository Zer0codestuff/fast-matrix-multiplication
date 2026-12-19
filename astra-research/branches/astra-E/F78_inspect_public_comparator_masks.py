"""Audit physical zero bands of the matched public p5 comparator under the same specialization rules."""
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as F
import sys,json,time
from sympy import Matrix
p=Path(__file__).parent;D=p.parent/'astra-D';sys.path.insert(0,str(D))
from audit_E_F03_common_factor import extract,profile

def run():
 J=json.loads((D/'audit_D88_F50_gauged_balanced_control_result.json').read_text());Z=J['branches'][0]['best'];orig=(2,4,5);q=tuple(Z['outer'][i]for i in range(3));X,sha=extract(J['source'],orig);pi=Z['outer_permutation'];assert q==tuple(orig[i]for i in pi);G=[Matrix(x)for x in Z['gauges']];I=[g.inv()for g in G];T=[]
 for U in X:
    V=[U[i]if (i+1)%3==j else {(b,a):z for (a,b),z in U[j].items()}for i,j in zip(pi,pi[1:]+pi[:1],strict=True)];M=[I[h]*Matrix(q[h],q[(h+1)%3],lambda a,b:V[h].get((a,b),0))*G[(h+1)%3]for h in range(3)];T.append(tuple({(a,b):F(str(S[a,b]))for a,b in product(range(S.rows),range(S.cols))if S[a,b]}for S in M));
 W=Z['partitions'];K=profile(T,W);J0=[];part=set()
 for a,g,h,u in Z['grouped']:
    assert part.isdisjoint(g);part.update(g);J0.append((a,g,h,u));
 J0 += [(2,[i],K[i],0)for i in range(len(T))if i not in part];assert sorted(i for a,g,h,u in J0 for i in g)==list(range(34));R=[]
 for a,g,h,u in J0:
    j=(a+1)%3;assert (j+2)%3==a;hh=tuple(sum(K[i][z]for i in g)if z==a else max(K[i][z]for i in g)for z in range(3));assert tuple(h)==hh,(g,hh,h);H=[(t,x)for t in g for x in range(K[t][a])];Z0={}
    for ax in range(3):
       b=(ax+1)%3;K0=[]
       for i,l in product(range(h[ax]),range(h[b])):
          x,y=i,l;t=g[0]
          if ax==a:t,x=H[i]
          elif b==a:t,y=H[l]
          if not any(x<W[ax][r] and y<W[b][s]for r,s in T[t][ax]):K0.append((i,l))
       if K0:Z0[ax]=K0
    R.append(dict(group=g,shape=hh,concat_axis=a,missing=Z0));
 print([z for z in R if z['missing']],flush=True);(p/'F78-D88-PUBLIC-P5-PHYSICAL-MASKS.json').write_text(json.dumps(dict(shape=Z['orientation'],rank=Z['rank'],source=J['source'],scope='actual zero entries from native grouped input/scatter linear maps, excluding possible other isotopies',groups=R),indent=2)+'\n')
if __name__=='__main__':run()
