"""Full certification of up-to-four local exterior releases; scout five after."""
from pathlib import Path
from itertools import permutations,combinations
from collections import Counter
import json,sys
p=Path(__file__).parent
P=p/'scout_F430_sequential_exterior_charges.py'
exec(compile(P.read_text().split('counts={}')[0],str(P),'exec'))
def bitindices(I):return [i for i in range(I.bit_length())if I>>i&1]
last={}
def stronger(J):
 k=len(J);E=[tuple(S[j][a]for j in J)for a in range(3)]
 O=[tuple(T[j][a]for j in J)for a in range(3)]
 N=(1<<k)-1
 po=[{}for _ in range(3)];pe=[{}for _ in range(3)]
 def rk(a,x):
  if x not in po[a]:po[a][x]=rank(O[a][i]for i in bitindices(x))
  return po[a][x]
 def re(a,x):
  if x not in pe[a]:pe[a][x]=rank(E[a][i]for i in bitindices(x))
  return pe[a][x]
 for a,b,c in permutations(range(3)):
  q=flat_rank(E,O[a],b,c)
  bad=False;dictI={}
  for I in range(N+1):
   if re(a,N^I)>rk(a,N^I):continue
   n=rk(b,I)
   need=k-q
   if q<k and (n<need or re(c,I)<I.bit_count()):bad=True;break
   H=I;f=False
   while True:
    if re(b,H)==rk(b,H) and re(c,I^H)==rk(c,I^H) and n-rk(b,H)>=need:
     dictI[I]=H;f=True;break
    if not H:break
    H=(H-1)&I
   if not f:bad=True;break
  if not bad:return (a,b,c,q,dictI)
 return None
def peel(J,covered):
 k=len(J)
 if k<=1:return None
 big=[rank(T[i][a]for i in J)for a in range(3)]
 for v in J:
  P=tuple(i for i in J if i!=v)
  if P not in covered:continue
  if sum(rank(T[i][a]for i in P)<big[a]for a in range(3))>=2:
   return v
 return None
result={};example={};remaining={};covered=set()
for k in range(1,1+int(sys.argv[1]if len(sys.argv)>1 else 4)):
 H=Counter();N=set();L=[]
 for J in combinations(range(32),k):
  v=peel(J,covered)
  if v is not None:
   H['peel']+=1;N.add(J);continue
  q=test(J)
  if q>=k:
   H['sequential']+=1;N.add(J);continue
  W=stronger(J)
  if W is not None:
   a,b,c,q,ex=W
   H[f'transverse_after_charge{q}']+=1;N.add(J)
   example.setdefault(f'{k}_{q}',dict(labels=J,axes=[a,b,c],q=q,partition_masks=ex))
  else:L.append(J);H['unresolved']+=1
 if k<=4:assert not L
 print(k,H,flush=True)
 result[k]=H;covered=N
 if L:remaining[k]=L
(p/'verify_F431_transverse_four_release.json').write_text(json.dumps(dict(hist=result,examples=example,unresolved=remaining),indent=2)+'\n')
