"""Exact width-three/four overlap list; fixed contacts after sacrificing h-1 terms."""
import argparse,collections,functools,itertools,json,sys
p=argparse.ArgumentParser();p.add_argument('--width',type=int,default=4);a=p.parse_args()
wmax=a.width;assert 3<=wmax<=4
sys.argv=[sys.argv[0]]
s=open('fmm_a791_minimal_overlap_batch_additivity.py').read().split('Z=collections.defaultdict(list);P=collections.defaultdict(list)')[0]
exec(s)
def xr(X):
 t=0
 for x in X:t^=x
 return t
def unpeel(S,K):
 for j in S:
  if j in K:continue
  if sum(not R(C[k][j],basis(C[k][i]for i in S if i!=j))for k in range(3))<2:return False
 return True
def known(S):
 # Both rank-17 scopes have direct checks; they are used only for the exact triples.
 return tuple(S) in [(113,172,180),(170,181,188)]
def ref(W,rs,x):
 # If x lies in the span of grade vectors W, recover its physical lift.
 H={}
 for w,r in zip(W,rs):
  while w:
   z=w.bit_length()-1
   if z not in H:H[z]=(w,r);break
   v,z=H[z];w^=v;r^=z
 y=0
 while x:
  z=x.bit_length()-1
  if z not in H:return None
  w,r=H[z];x^=w;y^=r
 return y
def projection_contact(S):
 h=len(S);X=[]
 for b in range(3):
  bvec=[C[b][j]for j in S]
  if len(basis(bvec))!=h-1:continue
  Z=[mask for mask in range(1,1<<h)if not xr(bvec[j]for j in bits(mask))]
  assert len(Z)==1
  E=[S[j]for j in bits(Z[0])];J=[j for j in S if j not in E]
  bb=xr(A[b][j]for j in E);assert not R(bb,B[b])
  if not bb:continue
  for a in range(3):
   if a==b:continue
   c=3-a-b
   # Does an outside functional in C have these exact values on the helpers?
   if len(basis(C[c][j]for j in S))!=len(basis((C[c][j]<<1)|(j in E)for j in S)):continue
   for m in range(1<<len(J)):
    KA=[j for k,j in enumerate(J)if m>>k&1]
    KC=[j for j in S if j not in KA]
    V=[A[c][j]for j in KC]
    if len(basis(V))!=len(basis(R(x,B[c])for x in V)):continue
    U=[A[a][j]for j in KA]+[A[a][j]^A[a][E[0]]for j in E[1:]]
    W=[R(x,B[a])for x in U]
    if len(basis(U))!=len(basis(W)):continue
    s0=ref(W,U,C[a][E[0]])
    if s0 is None:
     # A free gauge: choose a known old active factor, preserving the full certificate.
     Q=sorted(set(A[a][j]for j in I))
    else:Q=[A[a][E[0]]^s0]
    for aa in Q:
     assert not R(aa,B[a])
     if aa:X.append(dict(a=a,b=b,c=c,source=E,kill_A=KA,kill_C=KC,residual_a=aa,constant_b=bb,
                         gauge_free=s0 is None))
 return X
H=[j for j in range(313)if j not in I]
F=json.load(open('FMM-A790-helper-overlap-circuit-cover-w5.json'));assert F['complete']
M=[tuple(j)for j in F['minimum_closures']if len(j)<=wmax]
L=collections.defaultdict(set)
for S in M:
 L[len(S)].add(S)
 for k in range(len(S)+1,wmax+1):
  for U in itertools.combinations([j for j in H if j not in S],k-len(S)):
   T=tuple(sorted(S+U))
   if unpeel(T,S):L[k].add(T)
R0={};keys={}
for k in sorted(L):
 A0=[];B0=[];C0=[]
 for S in sorted(L[k]):
  V=lift(S)
  if V is not None:A0.append((S,V))
  elif known(S):B0.append(S)
  else:
   Q=projection_contact(S)
   C0.append((S,Q))
   for q in Q:
    kk=tuple((ax,q[key])for ax,key in sorted([(q['a'],'residual_a'),(q['b'],'constant_b')]))
    keys.setdefault(kk,[]).append(S)
 print(k,'unpeelable',len(L[k]),'batch',len(A0),'closed separate',len(B0),'open',len(C0),
  'fixed contacts available',sum(bool(q)for s,q in C0),flush=True)
 R0[k]=dict(batch=A0,closed_separate=B0,open=C0)
print('distinct fixed or freely chosen dyad contacts',len(keys),'frequency',[(k,len(v))for k,v in sorted(keys.items(),key=lambda x:-len(x[1]))[:18]],flush=True)
with open('FMM-A799-unpeelable-small-helpers-and-contacts.json','x')as f:
 json.dump(dict(packet=I,results=R0,contacts=[[k,v]for k,v in sorted(keys.items())]),f,separators=(',',':'));f.write('\n')
