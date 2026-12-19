"""Exploit A644 as a support-substitution leaf; retain exact eight-packet references."""
import json,itertools,collections
from fmm_a478_coupled_macro_substitution_closure import rank

q=json.load(open('FMM-A478-coupled-macro-substitution-closure.json'));T=json.load(open(q['source']))['cores'][3]['canonical_slots']
D={tuple(I):(F,E) for I,F,E in q['records']}; H=collections.Counter();R=[]
for I,F,E in q['records']:
 if len(I)!=8 or E[0]>=32:
  R.append([I,F,E]);continue
 D0=[rank([T[x][a]for x in I])for a in range(3)]
 best=E
 for k in (1,2):
  for X in itertools.combinations(I,k):
   J=tuple(x for x in I if x not in X)
   F1,E1=D[J];bound=28 if k==1 else E1[0]
   D1=[rank([T[x][a]for x in J])for a in range(3)]
   D2=[rank([T[x][a]for x in X])for a in range(3)]
   for a in range(3):
    if D1[a]+D2[a]!=D0[a]:continue
    for b in range(3):
     if b==a:continue
     g=(3 if b==1 else 4)*(F[b]-F1[b])
     if bound+g>best[0]:best=[bound+g,['A645_complete_seven_substitution',a,b,list(X),list(J),g]]
 assert best[0]<=32
 H[E[0],best[0]]+=1
 R.append([I,F,best])
q['records']=R
q['new_count']=[(a,b,n)for (a,b),n in sorted(H.items())]
q['scope']+=' Eight-subset leaves additionally use the complete A644 size-seven result.'
with open('FMM-A645-native-eight-from-complete-seven.json','x') as out:json.dump(q,out,separators=(',',':'));out.write('\n')
print(q['new_count'])
print('Eight total',collections.Counter(E[0]for I,F,E in R if len(I)==8))
