"""Actual constructive search seeds for the six remaining eight-flags without shared coloops."""
import json,random
from fmm_a480_coupled_macro_heterogeneous_exterior import dep
from fmm_a492_verified_mixed_bridge_seed_generator import coeff,V,xor

D=json.load(open('FMM-A645-native-eight-from-complete-seven.json'));T=json.load(open(D['source']))['cores'][3]['canonical_slots']
R=[];rr=random.Random(647);labels=[]
for I,M,E in D['records']:
 if len(I)!=8 or E[0]>=32:continue
 H=[T[i] for i in I]; P=dep(list(zip(*H)));z=0
 for u in P[1]:z|=u
 if z!=255:continue
 X=[(u<<(6*p),V(p,v),w<<(6*p)) for p in range(4) for u,v,w in H]
 F=coeff(X,24,27,24)
 R.append(X);labels.append(I)
 for s in range(120):
  i,j=rr.sample(range(4),2);u,x,w=rr.choice(H);p,y,z=rr.choice(H)
  if s%3:f,g=rr.randint(1,63),rr.randint(1,63)
  else:f,g=rr.choice([u for u in range(1,64) if u!=w]),rr.choice([u for u in range(1,64) if u!=p])
  ui,wi,fi=u<<(6*i),w<<(6*i),f<<(6*i);uj,wj,gj=p<<(6*j),z<<(6*j),g<<(6*j);aa,bb=V(i,x),V(j,y)
  S=[(ui^gj,aa,wi^fi^wj),(ui^uj^gj,bb,fi^wj),(ui^gj,aa^bb,fi^wj),(gj,aa,wi),(uj,bb,fi)]
  K={(ui,aa,wi),(uj,bb,wj)};Y=[z for z in X if z not in K]+S
  assert coeff(Y,24,27,24)==F and len(Y)==35
  R.append(Y);labels.append(I)
assert len(R)==6*121
with open('FMM-A647-native-eight-low-coloop-mixed-beam.txt','x')as fp:
 print(len(R),file=fp)
 for Y in R:
  print(len(Y),file=fp)
  for t in Y:print(*t,file=fp)
with open('FMM-A647-native-eight-low-coloop-mixed-beam-labels.json','x') as out:json.dump(labels,out)
