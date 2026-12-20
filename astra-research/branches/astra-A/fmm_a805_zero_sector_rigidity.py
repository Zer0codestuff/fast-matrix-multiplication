"""Rigidity after killing every helper in one remaining mode of a tight substitution."""
import collections,itertools,json,sys
s=open('fmm_a791_minimal_overlap_batch_additivity.py').read().split('Z=collections.defaultdict(list);P=collections.defaultdict(list)')[0];exec(s)
F=json.load(open('FMM-A799-unpeelable-small-helpers-and-contacts.json'))
H=json.load(open('FMM-A791-helper-minimal-closures-batch-w5.json'))
R0=[tuple(s)for s,q in F['results']['4']['open']]+[tuple(s)for s in H['open']['5']]
closed=collections.defaultdict(list);stat=collections.Counter();records=[]
for S in R0:
 h=len(S)
 for b in range(3):
  BQ=basis(C[b][j]for j in S)
  if len(BQ)!=h-1:continue
  for a in range(3):
   if a==b:continue
   c=3-a-b
   VC=[A[c][j]for j in S];WC=[C[c][j]for j in S]
   if len(basis(VC))!=len(basis(WC)):continue
   # B0 projection from the chosen raw complementary echelon section.
   XY=[dyad(C[a][j],A[c][j],D[c])for j in S]
   Z=[A[b][j]^C[b][j]for j in S]
   E=basis(x for t in range(D[b]) if
       (x:=__import__('functools').reduce(int.__xor__,(XY[i]for i,j in enumerate(S)if C[b][j]>>t&1),0)))
   target=[__import__('functools').reduce(int.__xor__,(x for x,v in zip(XY,Z)if v>>k&1),0)
       for k in range(D[b])]
   r=next((k for k,y in enumerate(target)if R(y,E)),None)
   stat[h,('excluded'if r is not None else 'compatible')]+=1
   if r is not None:
    closed[h].append(S)
    records.append(dict(helpers=S,mode_sacrifice=b,mode_force=a,mode_kill=c,
                        incompatible_coordinate=r,allowed_dimension=len(E),residual=hex(R(target[r],E))))
    break
  if S in closed[h]:break
print('stats',dict(stat),flush=True)
for h,V in sorted(closed.items()):print(h,'new exact full-rank packets',len(V),V,flush=True)
with open('FMM-A805-zero-sector-rigidity.json','x')as f:
 json.dump(dict(packet=I,closed=closed,certificates=records),f,indent=2);f.write('\n')
