"""Audit corrected exterior witnesses and the independently joined case-43 permutation hull."""
import json,collections,math
from fmm_a653_native_eight_independent_aggregate import koz,flat,matched,comp
from fmm_a656_native_eight_near_tight_small_grade_closure import C,T0,makemacro,add,rem,xi,rank
from fmm_a481_macro_one_block_flag_projection import change

Q=json.load(open('FMM-A663-native-eight-retracted-exterior-input.json')); E=json.load(open('FMM-A662-native-eight-second-verified-aggregate.json'))
O={tuple(r)for r in E['unresolved']};P=[]
for l in open('FMM-A663-native-eight-retracted-exterior-search-CORRECTED.log'):
 t,*x=l.split()
 if t!='BEST':continue
 i,k,g,a,c,p,r,slack,*q=map(int,x)
 if slack>=0:continue
 X=Q[k];assert X['case']==i and X['gain']==g
 I=C[i]['rep'];d,Z,M=makemacro(T0,I);A=X['axis'];K=X['kernel'];B=X['terms']
 if g:
  raw=[tuple(change(u,K)if a==A else u for a,u in enumerate(t))for t in M]
  assert matched(raw,B,list(range(len(M))))
  gain=max(flat(M,b)-flat(raw,b)for b in range(3)if b!=A)
  assert gain==g
 else:assert [tuple(t)for t in B]==M
 M1=[tuple(comp(u,q)if j==a else u for j,u in enumerate(t))for t in B]
 z=koz(M1,a,c,p,X['dims']);m=math.comb(c-1,p)
 assert z==r and r>(31-g)*m and z<=m*sum(all(t)for t in M1)
 for J,f in C[i]['members']:
  assert matched([T0[k]for k in J],[T0[k]for k in I],f)
  O.discard(tuple(J))
 P.append(dict(case=i,variant=k,charge=g,axis=a,compressed=c,exterior=p,projection=q,expected_rank=r,wedge_scale=m))
 print('CERT',i,k,g,a,c,p,r,flush=True)
print('exterior only total',6435-len(O),'unique reps',len({x['case']for x in P}))

A=[]
for ln in open('FMM-A665-native-eight-case43-far-hull-permutation-join.log'):
 if ln.startswith(('HIST ','TARGET ')):A.append(ln.strip())
B=[]
for ln in open('FMM-A666-native-eight-case43-far-hull-independent-replay.log'):
 if ln.startswith(('HIST ','TARGET ')):B.append(ln.strip())
assert A==B and len(A)==2
h=list(map(int,A[0].split()[1:]));r,m,d=map(int,A[1].split()[1:])
assert sum(h)==(1<<20)-1 and sum(h[1:])==d and m>0
for J,f in C[43]['members']:
 assert matched([T0[k]for k in J],[T0[k]for k in C[43]['rep']],f)
 O.discard(tuple(J))
print('case43 hull agrees',h,r,m,d)
print('TOTAL',6435-len(O),len(O))
with open('FMM-A667-native-eight-retracted-exterior-raw-audit.json','x')as f:json.dump(dict(exterior=P,hull=dict(case=43,compatibility_histogram=h,pair_span=r,raw_missing_slices=m),certified=6435-len(O),unresolved=sorted(O)),f,indent=2);f.write('\n')
