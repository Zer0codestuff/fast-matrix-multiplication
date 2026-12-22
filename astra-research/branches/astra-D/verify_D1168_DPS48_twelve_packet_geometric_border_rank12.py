#!/usr/bin/env python3
"""Compact exact minor receipt for saturated Koszul inverse border obstruction."""
from pathlib import Path
src=Path('scout_D1164_DPS48_twelve_arc_polar_koszul_ranks.py').read_text()
exec(src[:src.index('L=[]')])
from itertools import product,combinations,combinations_with_replacement
def minor(R):
  R=np.array(R,np.int64)%P
  C,r=mod(R,P).rref()
  cs=[next(j for j in range(R.shape[1])if C[i,j])for i in range(r)]
  C,t=mod(R[:,cs].T,P).rref();assert t==r
  rs=[next(j for j in range(R.shape[0])if C[i,j])for i in range(r)]
  d=int(mod(R[np.ix_(rs,cs)],P).det());assert d
  return dict(rank=r,minor_rows=rs,minor_cols=cs,det=d)
X=OO;selected=[]
for a in range(3):
 C=np.moveaxis(X,a,0)
 H=minor(C.reshape(len(C),-1))
 rows=H['minor_rows'];assert len(rows)==8
 X=np.moveaxis(C[rows],0,a);selected.append(rows)
# The previous compressed computations choose the RREF pivot columns explicitly.
X=OO;selected=[]
for a in range(3):
 C=np.moveaxis(X,a,0)
 L,d=mod(C.reshape(len(C),-1).T,P).rref()
 rows=[next(j for j in range(len(C))if L[i,j])for i in range(d)]
 assert len(rows)==8
 X=np.moveaxis(C[rows],0,a);selected.append(rows)
q=Path('scout-D1166-DPS48-twelve-koszul-saturated-inverse.json')
j=json.loads(q.read_text())[0]
assert j['pr']==[0,1,2]
R=np.array(j['R'],np.int64)
A=(R@X.reshape(8,64)%P).reshape(7,8,8)
Cflat=minor(A.transpose(2,0,1).reshape(8,56))
a,b,c=A.shape;p=3
U=list(combinations(range(a),p));V=list(combinations(range(a),p+1));D={v:i for i,v in enumerate(V)}
E=np.zeros((len(V)*c,len(U)*b),np.int64)
for j,u in enumerate(U):
  for k in range(a):
    if k in u:continue
    q0=D[tuple(sorted(u+(k,)))]
    E[q0*c:(q0+1)*c,j*b:(j+1)*b]+=(-1)**sum(t<k for t in u)*A[k].T
e0=minor(E);assert e0['rank']==220
Q,d=mod(E.T%P,P).nullspace();assert d==60
K=np.array([[int(Q[i,j])for i in range(len(V)*c)]for j in range(d)],np.int64).reshape(d,len(V),c)
L=np.zeros((len(U),d,a,c),np.int64)
for j,u in enumerate(U):
  for k in range(a):
    if k in u:continue
    q0=D[tuple(sorted(u+(k,)))]
    L[j,:,k,:]=(-1)**sum(t<k for t in u)*K[:,q0,:]
L=L.reshape(len(U)*d,a*c)
l0=minor(L);assert l0['rank']==48
Q,d=mod(L%P,P).nullspace();assert d==8
N=np.array([[int(Q[j,i])for j in range(a*c)]for i in range(d)],np.int64).reshape(d,a,c)
w0=[]
for i,j in combinations_with_replacement(range(d),2):
 q1=[]
 for u,v in combinations(range(a),2):
  for s,t in combinations(range(c),2):
   x=N[i,u,s]*N[j,v,t]-N[i,u,t]*N[j,v,s]
   if i!=j:x+=N[j,u,s]*N[i,v,t]-N[j,u,t]*N[i,v,s]
   q1.append(x%P)
 w0.append(q1)
h0=minor(np.array(w0).T);assert h0['rank']==32
assert Cflat['rank']==8
D=dict(modulus=P,root=z0,selected_ambient_coordinates=selected,A_projection=R.tolist(),
       target_arc_sha=sha256(Path('verify-D1158-DPS48-twelve-product-exact-first-mixed-arc.json').read_bytes()).hexdigest(),
       minors=dict(C_factor=Cflat,saturated_Koszul=e0,inverse_constraints=l0,Veronese_compound=h0))
s=json.dumps(D,separators=(',',':'))+'\n';p=Path('verify-D1168-DPS48-twelve-packet-exact-geometric-border-rank-12.json');p.write_text(s)
print([(k,v['rank'],v['det'])for k,v in D['minors'].items()],sha256(s.encode()).hexdigest())
