"""Finite check of color cases for a 3-product mixed-free buffer
with the third full marginal having rank 3."""
import itertools as it, collections as co,json
from pathlib import Path
C=co.Counter();example={}
K=range(3)
for U0 in it.product(range(4),repeat=9):
 U=[U0[3*i:3*i+3]for i in K]
 # Bit 1 is S-exclusive, bit 2 is E-exclusive, 0 is shared.
 S={}
 for h,g in it.permutations(K,2):
    S[h,g]=[i for i in K if U[h][i]&1 and U[g][i]&2]
 if S[0,1]or S[1,0]or any(len(L)==1 for L in S.values()):continue
 if set().union(*(set(W)for W in S.values()))!=set(K):continue
 if any(len(L)==2 and len({U[3-h-g][i]for i in L})!=1 for (h,g),L in S.items()):continue
 mixed={h for h in (0,1)if 3 in U[h]}
 assert len(mixed)<=1
 if not mixed:
    a=set(U[0]+U[1])-{0};assert a in ({1},{2});typ=('unambiguous',next(iter(a)))
 else:
    h=next(iter(mixed));g=1-h
    if not (S[g,2]or S[2,g]):
       assert not any(U[g]);typ=('common',g)
    else:
       L=S[g,2]or S[2,g];assert len(L)==2
       i=next(i for i in K if i not in L)
       assert U[h][i]==3 and U[g][i]==0
       a=U[g][L[0]];assert a in (1,2) and U[g][L[1]]==a
       assert all(U[h][j]==a for j in L)  # otherwise the mixed-only slot has a singleton opposite edge.
       if a==2:
          assert U[2][i]==1 and all(U[2][j]&1 for j in L)
       typ=('two-side-plus-mixed',a,h)
 C[str(typ)]+=1;example[str(typ)]=U
print(sum(C.values()),dict(C))
with Path('FMM-A1712-three-crossing-independent-support-replay-result.json').open('x')as file:json.dump(dict(tally=C,example=example),file,indent=2)
