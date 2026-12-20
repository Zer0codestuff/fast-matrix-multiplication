"""Exact simultaneous sector rigidity over all quotient kernels and split retractions."""
import collections,itertools,json,sys
s=open('fmm_a791_minimal_overlap_batch_additivity.py').read().split('Z=collections.defaultdict(list);P=collections.defaultdict(list)')[0];exec(s)
F=json.load(open('FMM-A799-unpeelable-small-helpers-and-contacts.json'))
H=json.load(open('FMM-A791-helper-minimal-closures-batch-w5.json'))
O0=json.load(open('FMM-A805-zero-sector-rigidity.json'))
G=set(tuple(x)for x in O0['closed']['4'])|set(tuple(x)for x in json.load(open('FMM-A802-four-helper-fixed-contact-closed.json'))['closed'])
G5=set(tuple(x)for x in O0['closed']['5'])
L=[tuple(S)for S,Q in F['results']['4']['open'] if tuple(S)not in G]+[tuple(S)for S in H['open']['5'] if tuple(S)not in G5]
def xr(V):
 x=0
 for v in V:x^=v
 return x
def spaces(n):
 A0={frozenset([0])};L=list(A0)
 for U in L:
  for j in range(1,1<<n):
   if j in U:continue
   V=U|frozenset(j^w for w in U)
   if V in A0:continue
   L.append(V);A0.add(V)
 return sorted(A0,key=lambda U:(len(U),tuple(sorted(U))))
SP={n:spaces(n)for n in [4,5]};assert [len(SP[n])for n in [4,5]]==[67,374]
def dual(K,h):
 return list(basis(j for j in range(1,1<<h)if all((w&j).bit_count()%2==0 for w in K)).values())
du={n:{K:dual(K,n)for K in SP[n]}for n in [4,5]}
def shift_compatible(z,oldB,K):
 return (z in K)==(oldB==0)
def outside_funcs(V):
 # All distinct coordinate functionals on the quotient span, encoded on helper positions.
 R0=[sum(1<<j for j,x in enumerate(V)if x>>i&1)for i in range(max(V).bit_length())]
 V0=[0]
 for x in basis(R0).values():V0+=list(y^x for y in V0)
 return V0[1:]
def miss(V,k):
 return len(basis(V))==len(basis(R(x,B[k])for x in V))
def detect(S):
 h=len(S)
 X=[[A[k][j]for j in S]for k in range(3)]
 Y=[[C[k][j]for j in S]for k in range(3)]
 W=[outside_funcs(V)for V in Y]
 assert all(len(W[k])+1==1<<len(basis(Y[k]))for k in range(3))
 rets=[[miss([X[k][j]for j in bits(E)],k)for E in range(1<<h)]for k in range(3)]
 xsum=[[xr(X[k][j]for j in bits(E))for E in range(1<<h)]for k in range(3)]
 Q=[];allsol=0
 for b in range(3):
  d=len(basis(Y[b]));v=(1<<h)-1
  if d!=h-1:continue
  L0=[E for E in range(1,1<<h)if not xr(Y[b][j]for j in bits(E))];assert len(L0)==1
  z=L0[0];oldB=xsum[b][z]
  P0=[K for K in SP[h]if shift_compatible(z,oldB,K)]
  hit=[];surv=[]
  for K in P0:
   R0=None
   for a in range(3):
    if a==b:continue
    c=3-a-b
    for m in W[a]:
     V=[xsum[c][m&u]for u in du[h][K]]
     if not any(V):continue
     # C will kill its assigned helpers AND this nonzero whole A-outside wing.
     # A kills the complementary helpers. The ground projection is then exactly T_I.
     for E in range(1<<h):
      if not rets[a][v^E] or not rets[c][E]:continue
      Y0=[X[c][j]for j in bits(E)]
      if miss(Y0+V,c):
       R0=dict(force=a,kill=c,lambda_mask=m,C_kill_mask=E,wing=[hex(x)for x in V])
       break
     if R0:break
    if R0:break
   if R0:hit.append([sorted(K),R0])
   else:surv.append(sorted(K))
  Q.append(dict(axis_sacrifice=b,relation=z,constant_b=oldB,kernels_total=len(P0),kernels_survive=surv,certificates=hit))
  if not surv:return True,Q
 return False,Q
V=collections.defaultdict(list);Z=collections.defaultdict(list)
for S in L:
 ok,q=detect(S)
 (V if ok else Z)[len(S)].append(dict(helpers=S,profiles=q))
for h in sorted(set(V)|set(Z)):
 print(h,'new excluded',len(V[h]),'open',len(Z[h]),'excluded sets',[z['helpers']for z in V[h]][:25],flush=True)
 for z in Z[h][:10]:
  print('open',z['helpers'],[(j['axis_sacrifice'],j['kernels_total'],len(j['kernels_survive']))for j in z['profiles']],flush=True)
with open('FMM-A817-joint-sector-kernel-rigidity.json','x')as f:
 json.dump(dict(packet=I,closed=V,open=Z),f,separators=(',',':'));f.write('\n')
