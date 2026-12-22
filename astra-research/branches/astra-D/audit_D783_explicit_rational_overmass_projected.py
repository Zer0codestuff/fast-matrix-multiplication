#!/usr/bin/env python3
"""Find exact rational invariant mixture with identity mass >1/64.

Conjugation average is represented by its 15 invariant coordinates, and
D783 explains a finite rational orbit expansion, if literal factors desired.
"""
from pathlib import Path
src=Path('audit_D782_small_exact_amplitude_dual_obstruction.py').read_text()
setup,sep,_=src.partition('\nS=[s.Rational(i,2)')
assert sep
exec(setup)
cert=json.loads(Path('audit-D782-small-exact-amplitude-dual-obstruction.json').read_text())['exact_certificate']
base_desc=[('base',i) for i in range(64)]
descr=list(base_desc)
sig=[np.array(eval_(a,b,(a@b).T),dtype=np.float64)/256 for a,b in T]
want=np.mean(sig,axis=0)
orths=[(i,j) for i in range(4) for j in range(i+1,4)]
def cay(eps,i,j,R=s.eye(4)):
 B=R.copy()
 B[i,i]=B[j,j]=(1-eps*eps)/(1+eps*eps)
 B[i,j]=2*eps/(1+eps*eps);B[j,i]=-B[i,j]
 return B
for q in (10,30,100,300):
 for i0,(a,b) in enumerate(T[1:],1):
  a=a.astype(np.float64)/4;b=b.astype(np.float64)/4
  for i,j in orths:
   for sg in (-1,1):
    eps=sg/q
    x=np.array(cay(eps,i,j),dtype=np.float64)
    for side in (0,1):
     aa,bb=(a@x,b) if side==0 else (a,b@x)
     sig.append(np.array((aa[idx[:,:,0],idx[:,:,1]]*bb[idx[:,:,2],idx[:,:,3]]*((aa@bb).T)[idx[:,:,4],idx[:,:,5]]).sum(axis=1)))
     descr.append(('tan',i0,sg,q,i,j,side))
for i,item in enumerate(cert):
 e,d=item['parity']
 a,b,c,u=[[s.Rational(x) for x in z] for z in item['quaternions']]
 A,B=make(a,b,e),make(c,u,d)
 sig.append(np.array(evalQ(A,B,(A*B).T),dtype=np.float64));descr.append(('cert',i))
cost=np.zeros(len(sig));cost[0]=-1
res=linprog(cost,A_eq=np.stack(sig,axis=1),b_eq=want,bounds=(0,None),method='highs')
print('status',res.message,'mass',res.x[0])
assert res.success and res.x[0]>1/64+1e-8
ids=[i for i,x in enumerate(res.x) if x>1e-9]
def atom(desc):
 if desc[0]=='base':
  a,b=T[desc[1]]
  return s.Matrix(a)/4,s.Matrix(b)/4
 if desc[0]=='tan':
  _,i0,sg,q,i,j,side=desc
  a,b=T[i0]; a=s.Matrix(a)/4; b=s.Matrix(b)/4
  x=cay(s.Rational(sg,q),i,j)
  return (a*x,b) if not side else (a,b*x)
 e,d=cert[desc[1]]['parity']
 a,b,c,u=[[s.Rational(x) for x in z] for z in cert[desc[1]]['quaternions']]
 return make(a,b,e),make(c,u,d)
L=[]
for k in ids:
 a,b=atom(descr[k])
 assert a.T*a==b.T*b==s.eye(4)
 L.append(evalQ(a,b,(a*b).T))
Y=s.Matrix(L).T
right=s.Matrix([s.Rational(sum(r[j] for r in rows),64*256) for j in range(15)])
p,free=Y.gauss_jordan_solve(right)
assert len(free)==0 and p[0]>s.Rational(1,64) and all(t>0 for t in p) and sum(p)==1 and Y*p==right
out={'exact_identity_probability':str(p[0]),'approximate_probability':float(p[0]),'relative_gain':float(64*p[0]-1),
     'invariant_system_rank':Y.rank(),'selected_orbits':len(ids),'choices':[{'atom':descr[k], 'weight':str(v)} for k,v in zip(ids,p)],
     'scope':'Exact 15 contraction values; finite rational conjugation group realizes Haar projection as proved in D783.'}
Path('audit-D783-explicit-rational-overmass-projected.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
