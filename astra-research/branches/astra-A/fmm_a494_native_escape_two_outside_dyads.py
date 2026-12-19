"""Complete local escape with exactly 2 nonnative retained dyads, leveraging same WU quotient grade."""
from pathlib import Path
from itertools import product,combinations
from functools import reduce
from operator import xor
import argparse,json,collections
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix
from fmm_a486_macro_native_bridge_overlap_algebra import dy,quotient,triple,xr

def basis(L):
 H={}
 for x in L:
  y=red(x,H)
  if y:H[y.bit_length()-1]=y
 return H

def red(x,H):
 for i in sorted(H,reverse=True):
  if x>>i&1:x^=H[i]
 return x

def slices(T,m):return [xr(dy(u,w,6)for u,v,w in T if v>>j&1)for j in range(m)]

def reconstruct(A,S):
 D={};
 for i,x in enumerate(A):
  c=1<<i
  while x:
   j=x.bit_length()-1
   if j not in D:D[j]=(x,c);break
   y,b=D[j];x^=y;c^=b
  assert x
 v=[0]*len(A)
 for i,x in enumerate(S):
  while x:
   j=x.bit_length()-1;y,c=D[j];x^=y
   for j0 in ix(c):v[j0]^=1<<i
 return v

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();d=json.loads(a.source.read_bytes());T=[tuple(z)for z in d['cores'][3]['canonical_slots']];Y=T+[(40,0,63)];V=[x[1]for x in Y];D=[dy(u,w,6)for u,v,w in Y];S=basis(D);assert len(S)==15 and xr(D)==0;target=slices(T,9);G=collections.defaultdict(list);atoms={dy(u,w,6):(u,w)for u,w in product(range(1,64),repeat=2)};assert len(atoms)==3969
 for q in atoms:G[red(q,S)].append(q)
 assert len(G[0])==16;P=[]
 for g,C in G.items():
  if not g:continue
  for x,y in combinations(C,2):P.append((x,y,x^y));
 groups=[];R=[];W=[];
 for J in combinations(range(16),4):
  us=[V[j]for j in J];B={x^us[0]for x in us[1:]};
  if rank(B)!=2:continue
  assert len(B)==3
  I=[j for j in range(16)if j not in J];D0=[D[i]for i in I];S0=basis(D0);H=collections.defaultdict(list)
  for p,q,v in P:H[red(v,S0)].append((p,q));
  for x in sorted(B):
   t0=slices([(u,quotient(v,x),w)for u,v,w in T],8);miss={red(y,S0)for y in t0}-{0};assert len(miss)==1;z=miss.pop();L=H[z];idx=len(groups);pairs=[];extensions=0;
   for p,q in L:
    D1=D0+[p,q];F=basis(D1);assert len(F)==14 and all(not red(t,F)for t in t0);miss={red(v,F)for v in target}-{0};assert len(miss)==1;g=miss.pop();A1=[v for v in atoms if red(v,F)==g];extensions+=len(A1);
    pairs.append([atoms[p],atoms[q],len(A1)]);
    if A1:
     for v in A1:
      D2=D1+[v];Z=reconstruct(D2,target);terms=[(atoms[y][0],z0,atoms[y][1])for y,z0 in zip(D2,Z)];assert slices(terms,9)==target and all(x[1]for x in terms) and terms[-1][1]==x;W.append(dict(card=idx,derived_indices=I,rank15=terms));
   groups.append(dict(omitted=J,x=x,pair_count=len(L),pairs=pairs,extensions=extensions))
 expected=[q for q in combinations(range(16),4)if not xr(V[i]for i in q)];assert len(expected)*3==len(groups)==18
 print('atoms',len(atoms),'outgrade classes',len(G)-1,'same grade pairs',len(P),'cards',len(groups),'viable cards',sum(x['extensions']>0 for x in groups),'pairs',sum(x['pair_count']for x in groups),'exact new schemes',len(W),flush=True);
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),pair_count=len(P),grade_classes=len(G)-1,cards=groups,witnesses=W,scope='For a block in an independent three-bridge saving, 14 retained dyads must cover T_i / x, and one rank-one dyad with output x finishes. At exactly two nonnative retained dyads, the other twelve are a subset of the 16 canonical WU atoms, hence omitted four V labels must form an affine binary plane. Outside dyads share a grade and their difference matches the unique missing projected direction. Complete over F2 for exactly two nonnative retained dyads; every extension reexpands the full core coefficients and the prescribed output x.'),f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()
