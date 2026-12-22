from leading import *
from itertools import combinations_with_replacement
P=[]
for i in range(64):
 P.append(tuple(2*((i>>(2*a))&3).bit_count()for a in range(3)))
W=[]
cc=Counter()
f=open('leading63.csv','w')
for a,b,c in combinations_with_replacement(range(1,64),3):
 T=(a,b,c)
 # Direct expansion coefficient of rank and of 1/3 the native volume.
 # Repeated types receive the same multiplicity denominator on both.
 d=sum(math.prod(P[t][i]for i,t in enumerate(pp))for pp in permutations(T))
 k=C(T)
 f.write(f'{a},{b},{c},{k},{d}\n')
 cc[(3*k>d)-(3*k<d)]+=1
 if 3*k<d:W.append((3*k-d,T,k,d))
print(json.dumps(dict(profile_counts=cc,examples=sorted(W)[:30]),sort_keys=True))
