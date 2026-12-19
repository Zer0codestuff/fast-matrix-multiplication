import json
from fmm_a481_macro_one_block_flag_projection import makemacro,change
D=json.load(open('FMM-A480-heterogeneous-macro-exterior-size7.json'))['classes'];X=json.load(open('FMM-A481-one-block-substitution-koszul-size7.json'))['results'];X={tuple(r['rep']):r for r in X};T=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'))['cores'][3]['canonical_slots'];R=[]
for i,q in enumerate(D):
 if q['bound']>=28 or i in [0,6,7,8,9,22]:continue
 I=q['rep'];d,Z,M=makemacro(T,I);F=[d[0]*4,d[1]*3,d[2]*4];s=X[tuple(I)]['certificate'];z=q['certificate'];
 if s:
  a=s['kernel_axis'];g=s['gain'];G=[x<<(3*d[a])for x in s['kernel']];L=[tuple(change(x,G)if j==a else x for j,x in enumerate(t))for t in M];
  R.append((i,1,g,F,s['flag'],s['flag_rank'],L))
 if z:R.append((i,0,0,F,z,z['matrix_rank'],M))
with open('FMM-A610-seven-exterior-projection-optimization-input.txt','x')as fp:
 print(len(R),file=fp)
 for i,b,g,F,Q,r,M in R:
  print(i,b,g,r,Q['axis'],Q['compressed'],Q['exterior'],*F,len(M),file=fp)
  print(*Q['projection'],file=fp)
  for t in M:print(*t,file=fp)
