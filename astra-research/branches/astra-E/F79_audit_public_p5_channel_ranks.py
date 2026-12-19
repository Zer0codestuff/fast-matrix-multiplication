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
 from flint import fmpq_mat
 R0=[list(__import__('itertools').accumulate((0,*x)))for x in W];D0=[sum(x)for x in W]
 P=dict(zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)), map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True));
 def flatten(T0):
    z=sorted({k for D1 in T0 for k in D1});return fmpq_mat([[str(D1.get(k,0))for k in z]for D1 in T0]);
 for a,g,h,u in Z['grouped']:
    assert part.isdisjoint(g);part.update(g);J0.append((a,g,h,u));
 J0 += [(2,[i],K[i],0)for i in range(len(T))if i not in part];assert sorted(i for a,g,h,u in J0 for i in g)==list(range(34));R=[];old=new=0
 for a,g,h,u in J0:
    j=(a+1)%3;assert (j+2)%3==a;hh=tuple(sum(K[i][z]for i in g)if z==a else max(K[i][z]for i in g)for z in range(3));assert tuple(h)==hh,(g,hh,h);H0=[];h1=list(hh)
    W0=[next(iter(T[i][j].values()))for i in g];
    assert all({k:v/W0[t]for k,v in T[i][j].items()}=={k:v/W0[0]for k,v in T[g[0]][j].items()}for t,i in enumerate(g))
    for c in range(max(K[i][a]for i in g)):
       U=[];V0=[]
       for t,i in enumerate(g):
          if c>=K[i][a]:continue
          Z0,Y0={},{};l=(a+2)%3
          for x in range(K[i][l]):
             for (s,k),v in T[i][l].items():
                if x<W[l][s]and c<W[a][k]:Z0[x,(R0[l][s]+x)*D0[a]+R0[a][k]+c]=v
          for x in range(K[i][j]):
             for (s,k),v in T[i][a].items():
                if c<W[a][s]and x<W[j][k]:Y0[x,(R0[a][s]+c)*D0[j]+R0[j][k]+x]=v*W0[t]
          U.append(Z0);V0.append(Y0)
       L,R1=flatten(U),flatten(V0);B0=L.rank();C0=R1.rank();
       rank=(L.transpose()*R1).rank()if B0==C0==1 else min(B0,C0);assert rank<=len(U)
       if rank<len(U):H0.append(dict(offset=c,before=len(U),after=rank,raw_ranks=[B0,C0]));h1[a]-=len(U)-rank
    r0=P[tuple(sorted(hh))];r1=P[tuple(sorted(h1))];old+=r0;new+=r1;R.append(dict(group=g,shape=hh,new_shape=h1,concat_axis=a,changes=H0,prior=r0,rank=r1))
 assert old==Z['rank'];print([z for z in R if z['changes']],old,new,flush=True);(p/'F79-D88-PUBLIC-P5-TWO-SIDED-CHANNEL-RANKS.json').write_text(json.dumps(dict(shape=Z['orientation'],prior=old,rank=new,source=J['source'],scope='actual physical dyadic contraction separately per blocked channel offset; no zero-mask substitution or generic gauge beyond pinned selection',groups=R),indent=2)+'\n')
if __name__=='__main__':run()
