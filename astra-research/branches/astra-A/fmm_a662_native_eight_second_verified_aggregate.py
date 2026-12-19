"""Rejoin independently counted grade dictionaries and replay the exact affine decision."""
import json,itertools,collections
from fmm_a656_native_eight_near_tight_small_grade_closure import C,T0,makemacro,add,rem,rank,xi
from fmm_a660_native_eight_case99_independent_exact_branch import closed

P=collections.defaultdict(list);S=collections.defaultdict(dict)
for line in open('FMM-A659-native-eight-near-tight-independent-replay.log'):
 t,*x=line.split()
 if t=='SIDE':
  cs,f,r,n,a,c=map(int,x);S[cs,f][r]=(n,a,c)
 if t=='PROFILE':
  cs,f,r,k,j,*L=map(int,x);I=iter(L);D={}
  for b in range(1,16):
   n=next(I);D[b]=[next(I)for _ in range(n)]
  assert next(I,None)is None
  P[cs,f].append((r,(k,j),D))
def zword(a,b,c,da,dc):
 u=0
 for i in xi(a):
  for j in xi(b):
   for k in xi(c):
    u^=1<<((k*4+j)*da+i)
 return u
def kword(a,b,d):
 return sum(a<<(d*i)for i in xi(b))
def solve(B,u):
 v=0
 while u:
  j=u.bit_length()-1
  if j not in B:return None
  z,w=B[j];u^=z;v^=w
 return v
R=json.load(open('FMM-A656-native-eight-near-tight-small-grade-closure.json'))
V=json.load(open('FMM-A654-native-eight-tight-shared-trace-parity.json'))
U={tuple(I)for I in json.load(open('FMM-A653-native-eight-independent-aggregate.json'))['unresolved']}
before=len(U)
U-={tuple(I)for x in V if x['closed']for I,q in C[x['case']]['members']}
ct=before-len(U);DOC=[]
for x in R:
 cs=x['case'];I=C[cs]['rep'];Q=C[cs]['certificate'];d,_,M=makemacro(T0,I);d=[4*d[0],3*d[1],4*d[2]];j=Q['axis'];a,b=[i for i in range(3)if i!=j];F=Q['projection'];sla=31*Q['scale']-Q['matrix_rank'];da,dc=d[a],d[b]
 assert len(S[cs,0])==len(S[cs,1])==sla+1
 def cut(v):return sum(((v&w).bit_count()%2)<<j for j,w in enumerate(F))
 H=[(v[a],cut(v[j]),v[b])for v in M]
 tar=0
 for a,b,c in H:tar^=zword(a,b,c,da,dc)
 tested=0;ok=[]
 for p,g,A in P[cs,0]:
  for q,h,B in P[cs,1]:
   if p+q>sla:continue
   tested+=1;G={}
   for b in range(1,16):
    for a in B[b]:
     for c in A[b]:add(G,zword(a,b,c,da,dc))
   if not rem(G,tar):ok.append((g,h,A,B))
 if x['closed']:assert not ok
 else:assert len(ok)==len(x['survivors'])
 e=[dict(g=g,h=h)for g,h,A,B in ok]
 if cs==99:
  for w,(g,h,A,B)in zip(e,ok):
   K=[];G={};L=[]
   for b,WW in B.items():
    for a in WW:
     q=add(G,kword(a,b,da),1<<len(L))
     if q is not None:K.append(q)
     L.append((b,a))
   u=[0]*dc
   for a,b,c in H:
    for k in xi(c):u[k]^=kword(a,b,da)
   F=[solve(G,q)for q in u]
   assert None not in F
   w.update(closed(L,K,F,A,dc))
   assert w['feasible'] is False
 final=not ok or (cs==99 and all(not o['feasible']for o in e))
 if final:U-={tuple(I)for I,q in C[cs]['members']}
 DOC.append(dict(case=cs,closed=final,joined=tested,projected_span_survivors=e))
 print(cs,final,tested,len(ok),flush=True)
print('TOTAL',6435-len(U),len(U),'NEW EXTERIOR',before-len(U)-ct,'NEW TRACE',ct)
with open('FMM-A662-native-eight-second-verified-aggregate.json','x')as f:json.dump(dict(certified=6435-len(U),unresolved=sorted(U),cases=DOC),f,indent=2);f.write('\n')
