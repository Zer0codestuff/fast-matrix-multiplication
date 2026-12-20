"""Audit the raw paired rank and two quotient modal ranks for every heavy projected rank-one atom."""
from itertools import product
from fractions import Fraction
import json,glob
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
D=[49,63,63]
def supp(x):return [i for i in range(len(x))if x[i]%2]
def bits(x):return sum(1<<j for j in x)
def cols(T,dim):return [bits(i for i,v in enumerate(T)if v>>j&1)for j in range(dim)]
def bas(L):
 B={}
 for v in L:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return B
def rem(x,B):
 for i in sorted(B,reverse=True):
  if x>>i&1:x^=B[i]
 return x
def loc(b):
 U=P[0][6*b:6*b+6]; W=P[2][6*b:6*b+6]
 V=P[1][9*b:9*b+9]if b<3 else [[sum(P[1][9*i+j][k]for i in range(3))for k in range(63)]for j in range(9)]
 return [bas(bits(supp(x))for x in V)for V in (W,V,U)]
out=[]
for name in sorted(glob.glob('FMM-A698-heavy-projected-rank1-block*-axis*-min1-seed2.json')):
 F=json.load(open(name));B,axis,w=F['profile'];k,l=[j for j in range(3)if j!=axis];u,v='uvw'[k],'uvw'[l];Q=loc(B)
 rs=[]
 for X in F['verified_solutions']:
  S=[0]*D[k]
  for h in X['anchors']:
   q=bits(supp(O[v][h]))
   for i in supp(O[u][h]):S[i]^=q
  C=cols(S,D[l]);C1=[rem(x,Q[k])for x in C];S1=[rem(x,Q[l])for x in S]
  PQ=[rem(x,Q[l])for x in cols(C1,D[k])]
  assert len(bas(PQ))==1
  assert [i for i,x in enumerate(PQ)if x]==X['first']
  assert next(x for x in PQ if x)==bits(X['second'])
  r,a,b=map(lambda z:len(bas(z)),(S,C1,S1));assert r>=max(a,b)
  N=[r-a,r-b];H=min(N)<=1;M=X['matsparsity']
  rs.append(dict(support=X['anchors'],raw_rank=r,pair_axis_projected_ranks=[a,b],native_intersection_dims=N,
    retraction_harmless=H,matroid_safe=M,excluded=H or M is True))
 print(B,axis,'loans',len(rs),'retraction',sum(x['retraction_harmless']for x in rs),'unclosed',[(len(x['support']),x['native_intersection_dims'])for x in rs if not x['excluded']],flush=True)
 out.append(dict(block=B,axis=axis,status=F['status'],profiles=rs))
with open('FMM-A700-all-projected-atoms-raw-audit.json','x')as f:json.dump(out,f,indent=2);f.write('\n')
