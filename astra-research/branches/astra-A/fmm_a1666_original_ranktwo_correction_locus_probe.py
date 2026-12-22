"""Find rank-two correcting slices spanning the allowed ray intersection modulo native d."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from flint import nmod_mat as Mat
from fmm_a1527_exact_completion_coordinates import exact
H=exact();p=1009
R=[]
for i,(D,E) in enumerate(zip(json.loads(Path('FMM-A1647-independent-double-ray-bilinear-replay.json').read_text()),json.loads(Path('FMM-A1648-third-quotient-native-rank10-rays.json').read_text()))):
 h,m=D['h'],D['mode'];ax=[m,h,3-h-m];F=sp.Matrix(D['forms']);A=[sp.Matrix(9,8,lambda j,k:H.get(tuple((idx,j,k)[ax.index(t)]for t in range(3)),0))for idx in range(8)]
 W=sp.Matrix.hstack(*F.nullspace());D0=sp.Matrix(list(map(sp.Rational,E['rays'][0]['ray'])))
 B=[Mat([[int(s.p)*pow(int(s.q),-1,p)%p for s in r]for r in M0.tolist()],p)for M0 in A]
 slots=[];attempt=0
 for n in range(1,9):
   for J in it.combinations(range(8),n):
     for eps in it.product([-1,1],repeat=n-1):
       f=[0]*8
       for j,v in zip(J,(1,*eps)):f[j]=v
       f0=sp.Matrix([f])
       if any(f0*D0) or not any(f0*W):continue
       if (sp.Matrix([a['phi']for a in slots]+[f])*W).rank()<=len(slots):continue
       M=sum((a*m for a,m in zip(f,B)),Mat(9,8,p));attempt+=1
       if M.rank()!=2:continue
       Y=sum((a*m for a,m in zip(f,A)),sp.zeros(9,8));assert Y.rank()==2
       slots.append(dict(phi=f))
       if len(slots)>=5:break
     if len(slots)>=5:break
   if len(slots)>=5:break
 print(i,h,m,'patches',len(slots),'attempted',attempt,'phi',[t['phi']for t in slots],flush=True)
 R.append(dict(i=i,h=h,m=m,forms=D['forms'],slots=slots,d=list(map(str,D0))))
with Path('FMM-A1666-original-ranktwo-correction-locus-probe.json').open('x')as file:json.dump(R,file)
