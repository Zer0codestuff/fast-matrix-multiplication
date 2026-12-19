"""Generate exact lifted local and cross-block quotient witnesses for the two open packets."""
from itertools import combinations
import json
from fmm_a481_macro_one_block_flag_projection import makemacro, change, kspaces
from fmm_a478_coupled_macro_substitution_closure import flat, compact

A=json.load(open('FMM-A480-heterogeneous-macro-exterior-size7.json'))['classes']
T=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'))['cores'][3]['canonical_slots']
def contract(M,spin,P):
 Z=list(zip(*M))
 X=Z[:]; X[spin]=[change(x,P) for x in Z[spin]]
 out=[compact(x) for x in X]
 return [d for d,_ in out],list(zip(*(x for _,x in out)))
def candidate_kernels(d,spin):
 for n in (1,2):
  for P in kspaces(d,n): yield tuple(P)
 # Mixed block-color kernels, including sums and independent colors across two blocks.
 a=4 if spin in (0,2) else 3
 for x in range(1,1<<d):
  for m in range(2,1<<a):
   P=sum(x<<(d*i) for i in range(a) if m>>i&1)
   if P!=x:yield (P,)
 for x in range(1,1<<d):
  for y in range(1,1<<d):
   yield (x|(y<<d),)
REC=[]
for case in (23,24):
 q=A[case];d,Z,M=makemacro(T,q['rep']);D=[d[0]*4,d[1]*3,d[2]*4]
 R=flat(list(zip(*M)),D);W={}
 for ax in range(3):
  for P in candidate_kernels(d[ax],ax):
   D1,T1=contract(M,ax,P);Y=flat(list(zip(*T1)), D1)
   g=max(R[j]-Y[j] for j in range(3) if j!=ax)
   if not g:continue
   key=(tuple(D1),tuple(T1));v=(g,ax,P,Y)
   if key not in W or W[key][0]<g:W[key]=v
 print('CASE',case,'witnesses',len(W), 'gains',sorted(set(v[0] for v in W.values())),flush=True)
 for (D1,T1), (g,ax,P,Y) in sorted(W.items(),key=lambda kv:(-kv[1][0],-sum(kv[1][3]),kv[1][1],kv[1][2]))[:70]:
  REC.append(dict(case=case,axis=ax,kernel=P,gain=g,modal_before=R,modal_after=Y,dims=D1,terms=T1))
with open('FMM-A630-native-seven-repeated-support-charge.json','x') as out:json.dump(REC,out,indent=2);out.write('\n')
with open('FMM-A630-native-seven-repeated-support-charge.txt','x') as f:
 print(len(REC),file=f)
 for ix,O in enumerate(REC):
  print(O['case'],ix,O['gain'],0,0,4,1,*O['dims'],len(O['terms']),file=f)
  print(0,0,0,0,file=f)
  for t in O['terms']:print(*t,file=f)
