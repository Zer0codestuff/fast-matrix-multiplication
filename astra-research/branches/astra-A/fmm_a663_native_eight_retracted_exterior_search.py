"""Generate exact true one-block charges, private and shared-mode, for the remaining eight packets."""
import json,itertools,collections
from fmm_a481_macro_one_block_flag_projection import makemacro, change, kspaces
from fmm_a478_coupled_macro_substitution_closure import flat,compact
D=json.load(open('FMM-A646-native-eight-heterogeneous-exterior-census.json'))['classes']
O={tuple(r)for r in json.load(open('FMM-A662-native-eight-second-verified-aggregate.json'))['unresolved']}
T=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'))['cores'][3]['canonical_slots']
def modal(M,D):return flat(list(zip(*M)),D)
R=[]
for i,x in enumerate(D):
 J=[I for I,_ in x['members']if tuple(I)in O]
 if not J:continue
 I=x['rep'];d,Z,M=makemacro(T,I);D0=[4*d[0],3*d[1],4*d[2]];F0=modal(M,D0);f=x['certificate']
 if f:R.append(dict(case=i,dims=D0,gain=0,flag=f,terms=M,kernel=[],axis=-1,priority=len(J)))
 Leaf={}
 for a in range(3):
  S=set()
  for e in (1,2):
   if e==2 and d[a]>6:continue
   S.update(kspaces(d[a],e))
  for K in S:
   L=list(zip(*M))
   L[a]=[change(v,K)for v in L[a]]
   C=[compact(x)for x in L];Q=[r for r,z in C];Z1=list(zip(*(z for r,z in C)))
   G=modal(Z1,Q);charge=max(F0[b]-G[b]for b in range(3)if b!=a)
   if not charge:continue
   if len(M)-sum(not all(t)for t in Z1)+charge<32:continue
   # Direct replay has one explicit 1-/2-dimensional kernel in the first block/lane.
   N=(tuple(Q),tuple(Z1))
   v=dict(case=i,dims=Q,gain=charge,flag=None,terms=Z1,kernel=K,axis=a,priority=len(J),flat_before=F0,flat_after=G)
   if N not in Leaf or Leaf[N]['gain']<charge:Leaf[N]=v
 L=sorted(Leaf.values(),key=lambda x:(-x['gain'],-min(x['dims']),-sum(x['flat_after']),x['axis'],x['kernel']))
 # Keep four best in each charged mode and enough high-gain alternatives.
 Used=collections.Counter()
 for z in L:
  a=z['axis']
  if Used[a]>=4:continue
  Used[a]+=1;R.append(z)
 print(i,len(J),len(Leaf),Used,flush=True)
R.sort(key=lambda x:(x['gain']==0,-x['priority'],-x['gain'],x['case'], x['axis']))
with open('FMM-A663-native-eight-retracted-exterior-input.json','x')as f:json.dump(R,f,indent=2);f.write('\n')
with open('FMM-A663-native-eight-retracted-exterior-input.txt','x')as f:
 print(len(R),file=f)
 for ix,O in enumerate(R):
  q=O['flag'] or dict(compressed=4,exterior=1,axis=0,matrix_rank=0,projection=[0]*4)
  print(O['case'],ix,O['gain'],q['matrix_rank'],q['axis'],q['compressed'],q['exterior'],*O['dims'],len(O['terms']),file=f)
  print(*q['projection'],file=f)
  for t in O['terms']:print(*t,file=f)
