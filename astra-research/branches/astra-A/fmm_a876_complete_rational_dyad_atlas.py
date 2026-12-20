"""Express the fully classified rational rank-one locus as a union of linear dyad spaces."""
import collections,itertools,json,math
from fractions import Fraction as Q
s=open('fmm_a871_corrected_two_adic_lifts.py').read().split('rng=random.Random')[0];exec(s)
F=json.load(open(f'FMM-A873-corrected-two-adic-fibre-classes-free{a.axis}.json'))
G=json.load(open(f'FMM-A874-two-adic-node-obstruction-free{a.axis}.json'))
H=json.load(open(f'FMM-A874-two-adic-extra-tangent-rejection-free{a.axis}.json'))
K=json.load(open(f'FMM-A875-corrected-recentered-two-adic-nodes-free{a.axis}.json'))
assert F['complete_atoms'] and K['complete'] and all(v['done_two_pure_branches']for v in G['branches'])
assert not F['classes'].get('unknown_no_base')
GF=G['branches']+[t['data']for t in K['branches']]
F0=F['classes']['certified']+[t for t in H['branches']if t['complete']]
assert len(F0)+len(GF)+len(F['classes'].get('excluded',[]))==len(F['classes']['certified'])+len(F['classes']['unknown_tangent'])+len(F['classes']['unknown_mixed_cross'])+len(F['classes'].get('excluded',[]))
assert all(len(D0['u_basis'])==1 or len(D0['v_basis'])==1 for D0 in F0)
R=[np.multiply.outer(x,y).ravel().astype(np.int64)for x,y in zip(A,B)]
M=flint.fmpq_mat([[int(x[k])for x in R]for k in piv]).inv()
O0={}
for k,(x,y)in enumerate(zip(A,B)):
 a0,b0=norm(x),norm(y);z=1
 z=math.gcd(*x)*math.gcd(*y)
 if next(q for q in x if q)<0:z=-z
 if next(q for q in y if q)<0:z=-z
 O0[a0,b0]=tuple(Q(int(j==k),z)for j in range(n))
def coords(U,V):
 u,v=norm(U),norm(V)
 if (u,v)in O0:return O0[u,v]
 D0=np.multiply.outer(u,v).ravel().astype(np.int64)
 X=M*flint.fmpq_mat([[int(D0[k])]for k in piv])
 Q0=tuple(Q(str(X[k,0]))for k in range(n))
 T=collections.Counter()
 for c,w in zip(Q0,R):
  if c:
   for j in np.flatnonzero(w):T[int(j)]+=c*int(w[j])
 assert {i:v for i,v in T.items()if v}=={int(i):int(D0[i])for i in np.flatnonzero(D0)}
 O0[u,v]=Q0;return Q0
def rowspace(F):
 Z=flint.fmpq_mat([[str(x)for x in v]for v in F])
 W,r=Z.rref()
 return tuple(tuple(Q(str(W[i,j]))for j in range(W.ncols()))for i in range(r))
families={}
def register(U,V):
 assert len(U)==1 or len(V)==1
 D0=[coords(x,y)for x,y in itertools.product(U,V)]
 J=rowspace(D0)
 if J in families:return
 families[J]=dict(u_basis=U,v_basis=V,coordinates=[[[i,str(x)]for i,x in enumerate(v)if x]for v in J],
                     generators=[[[i,str(x)]for i,x in enumerate(v)if x]for v in D0])
for D0 in F0:register(D0['u_basis'],D0['v_basis'])
for D0 in GF:
 U,V=D0['u_basis'],D0['v_basis'];register(U,V[:1]);register(U[:1],V)
# Independent truth control: an exact subset membership for every genuine source dyad.
Rows=[]
for W in families:
 B0=[(next(j for j,x in enumerate(v)if x),[(j,x)for j,x in enumerate(v)if x])for v in W]
 Rows.append((B0,{j for k,L in B0 for j,x in L}))
def belongs(V):
 R={j:x for j,x in enumerate(V)if x}
 for B0,S in Rows:
  if any(k not in S for k in R):continue
  Q0=R.copy()
  for k,L in B0:
   if q:=Q0.get(k,0):
    for j,x in L:
     t=Q0.get(j,0)-q*x
     if t:Q0[j]=t
     elif j in Q0:del Q0[j]
  if not Q0:return True
 return False
for V in O0.values():assert belongs(V)
for W in json.load(open(f'FMM-A871-corrected-two-adic-lifts-free{a.axis}.json'))['exact']:
 assert belongs([Q(x)for x in W['coords']])
Z=collections.Counter(len(v['coordinates'])for v in families.values())
print('axis',a.axis,'all certified rational dyad families',len(families),'dimensions',dict(Z),'unique exact generators',len(O0),flush=True)
with open(f'FMM-A876-complete-rational-dyad-atlas-free{a.axis}.json','x')as file:
 json.dump(dict(axis=a.axis,complete=True,field='Q (and same normalized local rational points proof via Q2)',families=list(families.values())),file,separators=(',',':'));file.write('\n')
