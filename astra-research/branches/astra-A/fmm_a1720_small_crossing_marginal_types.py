"""Finite dimension/support ledger for inseparable four-crossing buffers.
A type is (shared, exclusive pure S, exclusive pure E, both-color directions).
"""
from pathlib import Path
import itertools as it,json,collections as co
def chars(u):return [z for z,n in zip('lsem',u)for _ in range(n)]
def allowed(X):
 if 'm'in X:return X.count('l')==2
 return not ('s'in X and 'e'in X)
def rb(d):
 a,b,c=sorted(d)
 if a==0:return 0
 if a==1:return b
 if a==2 and b==2:return 3 if c<=3 else 4
 return a*b
T=[u for u in it.product(range(2),range(4),range(1,4),range(4))if sum(u)in (2,3)]
A=[];R=co.Counter();F=co.Counter()
for Z in it.combinations_with_replacement(T,3):
 V=list(map(chars,Z))
 if any(not any(allowed(o)and o[h]==v for o in it.product(*V))for h in range(3)for v in V[h]):
    R['not concise']+=1;continue
 if sum(s+b==0 for l,s,e,b in Z)>=2 or sum(e+b==0 for l,s,e,b in Z)>=2:
    R['two modes on a side']+=1;continue
 S=[l+s for l,s,e,b in Z];E=[l+e for l,s,e,b in Z]
 B=sum(b for l,s,e,b in Z)
 if rb(S)+rb(E)+B<=4:
    R['small pure rank caps']+=1;continue
 shape=tuple(sorted(map(sum,Z)));A.append(dict(Z=Z,shape=shape,S=S,E=E,bridge_directions=B,caps=[rb(S),rb(E)]));F[str(shape)]+=1
print('one mode types',len(T),'terminal types',len(A),dict(F),'crude closures',dict(R),flush=True)
for X in A:print(X,flush=True)
with Path('FMM-A1720-small-crossing-marginal-types-result.json').open('x')as file:json.dump(dict(all_types=T,excluded=R,open=A),file,indent=2)
