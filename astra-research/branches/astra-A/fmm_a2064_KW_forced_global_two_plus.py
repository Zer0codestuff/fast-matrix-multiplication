"""A2064: materialize actual two-native-plus global bridges identified by
A2063, not just abstract marginal fusions."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2027_KW_nonuniform_sections import tensor
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fractions import Fraction as Q

def build(S,axis,I,orient):
 i,j,k,l=I;u,v=orient
 if u:i,j=j,i
 if v:k,l=l,k
 z=S[i][axis]^S[j][axis]
 assert z and z==(S[k][axis]^S[l][axis])
 T=[t.copy()for t in S];q=T[i].copy();r=T[k].copy()
 q[axis]=T[j][axis];r[axis]=T[l][axis];T[i][axis]=T[k][axis]=z
 a,b=(axis+1)%3,(axis+2)%3
 T[i][a]^=T[k][a];T[k][b]^=T[i][b]
 if not all(T[i])or not all(T[k]):
  pass
 T.extend([q,r]);return [t for t in T if all(t)]

def main():
 p,F=next(load());S=list(map(enc,F))
 Z=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));P=Z['packets']
 A=json.load(open('FMM-A2063-KW-two-plus-four-packet-contact-result.json'))['supports']
 K=next(x for x in A if len(x['products'])==153)
 V=[];stats=Counter();seen=set();exactQ=[];L0=[]
 ref={(6*i+j,6*j+k):1<<(6*k+i)for i,j,k in product(range(6),repeat=3)}
 for o in K['contacts']:
  h=o['axis'];I=[r for t in o['pairing']for r in t];V0=o['vectors']
  L=[[i for i in P[q]if S[i][h]==w]for q,w in zip(I,V0)]
  if not all(L):continue
  stats['native exposed contact']+=1
  for J in product(*L):
   v=[F[i][h]for i in J]
   if len(pivots(v[:3]))==3:
    q=coordinate_target(v[:3],v[3])
    if q is not None and len(q)==3:exactQ.append(dict(indices=J,axis=h,relation=[str(q[i])for i in range(3)]+['-1']))
   for O in product(range(2),repeat=2):
    X=build(S,h,J,O);Y=tuple(sorted(map(tuple,X)))
    if Y in seen:continue
    seen.add(Y)
    if len(V)<16:assert tensor(X,6,6,6)==ref
    V.append(X);L0.append(dict(indices=J,axis=h,orientation=O,width=len(X)));stats[f'width {len(X)}']+=1
 print(stats,'rational native lifts',len(exactQ),flush=True)
 with Path('FMM-A2064-KW-global-two-plus-F2-seeds.txt').open('x')as file:
  file.write(str(len(V))+'\n')
  for X in V:
   file.write(str(len(X))+'\n')
   for t in X:file.write(' '.join(map(str,t))+'\n')
 with Path('FMM-A2064-KW-global-two-plus-constructive-seed-metadata.json').open('x')as file:json.dump(dict(source=p,counts=stats,metadata=L0,exact_characteristic_zero_relations=exactQ),file,indent=2)
if __name__=='__main__':main()
