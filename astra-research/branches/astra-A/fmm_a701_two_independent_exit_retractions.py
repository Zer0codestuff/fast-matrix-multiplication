"""Simultaneous uniform native retractions for two independently weighted exterior dyads."""
import json,itertools,collections
F=json.load(open('FMM-A700-all-projected-atoms-raw-audit.json'))
G=json.load(open('FMM-A693-dyad-one-wing-independent-bit.json'))
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
def bits(x):return sum(1<<j for j in x)
def piv(V):
 B={}
 for x in V:
  while x:
   i=x.bit_length()-1
   if i not in B:B[i]=x;break
   x^=B[i]
 return list(B.values())
def rank(V):return len(piv(V))
def cols(T,dim):return [bits(i for i,v in enumerate(T)if v>>j&1)for j in range(dim)]
def row(v):return bits(i for i,x in enumerate(v)if x%2)
def split(groups):
 # Independent representatives with quotas: Rado's theorem on the linear matroid.
 g=[(a,b)for a,b in groups if a]
 for e in range(1,1<<len(g)):
  S=[o for i,o in enumerate(g)if e>>i&1]
  if rank(v for n,L in S for v in L)<sum(n for n,L in S):return False
 return True
def cert(X,Y):
 Q=[X,Y]
 for c in range(3):
  b=[c,2-c]
  for a in itertools.product(range(2),repeat=4):
   G=[[]for _ in range(2)]
   for i in range(2):
    Q0=Q[i];r=Q0['r'];g=a[i]
    if r>b[i]:G[g].append((r-b[i],Q0['ambient'][g]))
    h=a[i+2];G[h].append((1,[Q0['d'][h]]))
   if all(map(split,G)):return [b,a]
 return None
out=[]
for case in F:
 B=case['block'];axis=case['axis'];k,l=[i for i in range(3)if i!=axis];u,v='uvw'[k],'uvw'[l]
 D=[len(O[p][0])for p in (u,v)]
 R=next(Q for Q in G if [Q['block'],Q['free_axis']]==[B,axis])
 src=next(V for V in [json.load(open(f'FMM-A698-heavy-projected-rank1-block{B}-axis{axis}-min1-seed2.json'))]if V['status']=='unsatisfiable')
 maps={i:(a,b)for i,a,b in R['reduced_anchor_pair_factors']}
 Q=[]
 for T,S in zip(case['profiles'],src['verified_solutions']):
  assert T['support']==S['anchors']
  if T['raw_rank']<=1:continue
  # Matrices qA*L and L*qB, built directly from raw original pairs and projected factors.
  Y=[[],[]]
  for side in range(2):
   p,q=((u,v)if side==0 else(v,u));H=[0]*D[1-side]
   for i in T['support']:
    w=bits(maps[i][side])
    for j,c in enumerate(O[q][i]):
     if c%2:H[j]^=w
   Y[side]=piv(H)
  assert list(map(len,Y))==T['pair_axis_projected_ranks']
  Q.append(dict(r=T['raw_rank'],ambient=Y,d=[bits(S['first']),bits(S['second'])],support=T['support']))
 Z=[];n=0;bad=0;C=collections.Counter()
 for i,X in enumerate(Q):
  for j,Y in enumerate(Q[i:],i):
   n+=1
   c=cert(X,Y)
   if c:C['radosplit']+=1
   else:
    bad+=1;Z.append(dict(i=i,j=j,supports=[X['support'],Y['support']],projected=[X['d'],Y['d']]))
 print(B,axis,'nontrivial rankone lifts',len(Q),'pairs',n,'not by uniform Rado retraction',bad,flush=True)
 out.append(dict(block=B,axis=axis,nontrivial=Q,tested_pairs=n,certified_pairs=n-bad,open_pairs=Z))
with open('FMM-A701-two-independent-exit-retractions.json','x')as f:json.dump(out,f,separators=(',',':'));f.write('\n')
