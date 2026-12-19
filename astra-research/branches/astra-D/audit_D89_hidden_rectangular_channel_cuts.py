"""Find full hidden M(2,k,r) restrictions of projected A palette masks, with an exact quadratic menu."""
from itertools import combinations
from functools import lru_cache as memo
from fractions import Fraction
from math import ceil
from collections import Counter
import json,time,sys
from flint import nmod_mat
from audit_D86_koszul_channel_cuts import D,sub,J,r,n
P=D/'audit_D87_multigraded_koszul_result.json'
if not P.exists():P=D/'audit_D86_koszul_channel_cuts_result.json'
A=json.loads(P.read_text())
# Primary Yang Theorems 1-2, Shitov for k=2, all valid over Q.
def matrix_lower(k,m):
    a,b=sorted((k,m))
    if a==1:return 2*b
    if a==2:return (7*b+1)//2
    if a==3:return (24*b+2+4)//5
    return (a+2)*b+a-3
directions=[(i,)for i in range(4)]+list(combinations(range(4),2))
def project(Q,k,prime):
    # Bilinear tensor projection obtained from A dual slice space by
    # restricting B inner side to the tested column directions.
    M=[[tuple(sum(w[4*i+j]for j in t)for i in range(2))for t in directions]for w in Q]
    for ids in combinations(range(len(directions)),k):
        Z=[tuple(x for i in ids for x in row[i])for row in M]
        if nmod_mat(Z,prime).rank()==2*k:return [directions[i]for i in ids]
    return None

def run():
  t=time.time();C={int(x):int(y)for x,y in A['constraints']};B=C.copy();O=[];cnt=0;F=Counter()
  for mask,old in sorted(C.items(),key=lambda z:(-int(z[0]).bit_count(),z[0])):
      H,Q0,m=sub(mask);d=len(Q0)
      for k in range(min(4,d//2),1,-1):
        v=matrix_lower(k,r)
        if v<=B.get(m,0):break
        cnt+=1;V=project(Q0,k,1009)
        if V is None:continue
        X=[tuple(sum(w[4*i+j]for j in S)for S in V for i in range(2))for w in Q0]
        assert nmod_mat(X,1013).rank()==2*k
        O.append(dict(mask=m,was=C.get(m,0),now=v,projection_columns=V,quotient_dim=d,rectangular_dimensions=[2,k,r],integer_quotient_basis=Q0,modular_surjectivity_rank=2*k));B[m]=v;F[(k,d,old,v)]+=1;break
  J0=dict(r=r,old=len(C),new=len(B),strengthened=len(O),tries=cnt,examples=O,source_base=P.name,mathematical_lower='https://arxiv.org/html/2609.14393v3',hist=[(list(k),v)for k,v in F.items()],constraints=sorted(B.items()),secs=time.time()-t)
  (D/'audit_D89_hidden_rectangular_channel_cuts_result.json').write_text(json.dumps(J0,separators=(',',':'))+'\n');print({k:v for k,v in J0.items()if k not in ('constraints','examples')},flush=True)
if __name__=='__main__':run()
