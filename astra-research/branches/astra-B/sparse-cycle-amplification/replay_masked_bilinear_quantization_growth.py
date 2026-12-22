#!/usr/bin/env python3
"""Exact atom amplitude, span, footprint and rescaling checks."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import random,json
from pathlib import Path
rt=Path(__file__).parent
p=(rt/'replay_masked_bilinear_growth_tradeoff.py').read_text();ns={'__file__':str(rt/'replay_masked_bilinear_growth_tradeoff.py')}
exec(p[:p.index('sl,su=growth(D)')],ns)
D=ns['D'];E=ns['E'];cf=ns['factors_equations'];T=ns['T'];S=Counter();r=random.Random(277853)

def rk(v):
 if not v:return 0
 a=[list(map(F,x)) for x in v];r=0
 for j in range(len(a[0])):
  ks=[k for k in range(r,len(a)) if a[k][j]]
  if not ks:continue
  k=ks[0];a[r],a[k]=a[k],a[r];z=a[r][j];a[r]=[x/z for x in a[r]]
  for k in range(r+1,len(a)):
   z=a[k][j];a[k]=[x-z*y for x,y in zip(a[k],a[r])]
  r+=1
 return r

def controls(D,E,w):
 R=len(D);n=len(E)*w;counts=[];eta=[];Gs=F(0);bad=0;goodo=0
 for a,b,c in D:
  vals=[abs(x*y*z) for x,y,z in product(a,b,c) if x*y*z]
  if not vals:continue
  h=min(vals);eta.append(h);G=sum(vals);Gs+=G
  X={i for i,j in E if any(a[i*w:i*w+w]) and any(b[j*w:j*w+w])}
  Y={j for i,j in E if any(a[i*w:i*w+w]) and any(b[j*w:j*w+w])}
  da=rk([a[i*w:i*w+w] for i in X]);db=rk([b[j*w:j*w+w] for j in Y]);counts.append((da,db))
  if da*2>=w and db*2>=w:
   o=sum(bool(v) for v in c);goodo+=o
   assert 4*G>=h*w*w*o
  else:bad+=1
  S['exact_atom_amplitudes_and_input_spans']+=1
 assert sum(da for da,db in counts)>=n and sum(db for da,db in counts)>=n
 assert bad<=4*(R-len(E))
 q=min(eta);eps=F(R,len(E))-1
 assert Gs/(len(E)*w*w)>=min(q*w/8,F(1,16)/eps)
 assert goodo<=4*Gs/(q*w*w)
 S['exact_global_guard_checks']+=1
 return q,Gs
eta,S0=controls(D,E,2);assert eta==1 and S0==32
shift=[]
for a,b,c in D:
 f=F(r.randrange(1,21),r.randrange(1,21));g=F(r.randrange(1,21),r.randrange(1,21))
 shift.append(([x*f for x in a],[x*g for x in b],[x/(f*g) for x in c]))
assert cf(shift)==T and controls(shift,E,2)==(1,S0)
# Sum remains exactly integral but individual primitive atom coefficients can
# have an arbitrarily fine grid, so η cannot be inferred from the target.
Dsmall=D[1:]
a,b,c=D[0];Dsmall.extend([(a,b,[F(101,100)*x for x in c]),(a,b,[-F(1,100)*x for x in c])])
assert cf(Dsmall)==T and controls(Dsmall,E,2)[0]==F(1,100)
S['nonintegral_atom_integral_target_falsifiers']=1
# Coordinate-permute/extend Strassen tensor-square into literal output matrix
# multiplication width4, verifying both zero equations and lane rank bounds.
def kin(a,b,n0):
 out=[0]*(n0**4)
 for i,j,k,l in product(range(n0),repeat=4):out[(i*n0+k)*n0*n0+j*n0+l]=a[i*n0+j]*b[k*n0+l]
 return out
D2=[tuple(kin(x,y,2) for x,y in zip(f,g)) for f,g in product(D,repeat=2)]
E2=list(product(range(4),repeat=2));T2=ns['identity'](D,E2,4)
assert cf(D2)==T2;eta2,S2=controls(D2,E2,4);assert eta2==1 and S2==S0*S0
out={**S,'Strassen_and_square_actual_growth':[int(S0),int(S2)],'rescaled_amplitude_invariance':True}
(rt/'MASKED-BILINEAR-QUANTIZATION-GROWTH-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
