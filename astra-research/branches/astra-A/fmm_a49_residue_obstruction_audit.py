"""Independent exhaustive audit and explicit tensor-slice witness for product quotient cuts."""
import numpy as np
from fmm_a48_residue_quotient_cuts import *
from fmm_a37_projection_lattice import kernel
from itertools import product

def independent_basis(rows):
   B=BitBasis(len(rows[0]))
   R=[]
   for r in rows:
      if B.insert(pack(r))[0]:R.append(r)
   return R

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('cuts',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
  sh,T=data(a.input);J=json.loads(a.cuts.read_bytes())
  k=J['mode'];i,j=(k+1)%3,(k+2)%3
  D=[list(map(primitive,t)) for t in T]
  X=[t[i][0] for t in D];Y=[t[j][0] for t in D];m,n=len(X[0]),len(Y[0])
  U=[tensor(x,y) for x,y in zip(X,Y)]
  S,E,old,lift=saturation(U,m*n);O=BitBasis(m*n)
  for t in U:O.insert(packd(t))
  W=[]
  for t in S:
     if O.insert(packd(t))[0]:W.append(t)
  q=len(W);assert q==J['coset_dimension']
  # Below q=14 enumerate all points; above it intersect coordinate
  # kernels in each branch, rather than A48's row-space quotient updates.
  Q=np.asarray([u for u in product(range(3),repeat=q) if any(u) and next(v for v in u if v)==1],dtype=np.int64) if q<14 else None
  branches=[np.eye(q,dtype=np.int64)]
  sizes=[len(Q) if Q is not None else len(branches)];cuts=[]
  for r in J['iterations']:
    side,la,lb,d,A0=r['cut']
    left,right=(X,Y) if side==i else (Y,X)
    omega=W if side==i else [{(p%n)*m+(p//n):x for p,x in t.items()} for t in W]
    nl,nr=len(left[0]),len(right[0])
    active=[y for x,y in zip(left,right) if sum(u*x[j] for j,u in la)%3 or sum(u*x[j] for j,u in lb)%3]
    assert len(active)==A0
    _,F0,_=kernel([list(v) for v in zip(*active)]) if active else (None,[list(map(int,np.eye(nr)[l])) for l in range(nr)],0)
    assert len(F0)==d
    p0=[];p1=[]
    for f in F0:
       assert all(sum(x*y for x,y in zip(v,f))%3==0 for v in active)
       p0.append([sum(u*v*w.get(nr*j+l,0) for j,u in la for l,v in enumerate(f))%3 for w in omega])
       p1.append([sum(u*v*w.get(nr*j+l,0) for j,u in lb for l,v in enumerate(f))%3 for w in omega])
    AA=np.asarray(p0,dtype=np.int64);BB=np.asarray(p1,dtype=np.int64)
    if Q is not None:
       R0=(Q@AA.T)%3; R1=(Q@BB.T)%3
       good=np.all(R0==0,axis=1)|np.all(R1==0,axis=1)|np.all(R0==R1,axis=1)|np.all((R0+R1)%3==0,axis=1)
       Q=Q[good];sizes.append(len(Q))
    else:
       retained={}
       for U in branches:
          E0=(U@AA.T)%3;E1=(U@BB.T)%3
          for P0 in (E0,E1,(E0-E1)%3,(E0+E1)%3):
             _,N,_=kernel(P0.tolist())
             if not N:continue
             V=(np.asarray(N,dtype=np.int64)@U)%3
             code=linrows([pack(row) for row in V.tolist()],q)
             retained.setdefault(code,V)
       if len(retained)>6000:continue
       branches=list(retained.values());sizes.append(len(branches))
    cuts.append(dict(side=side,rows_A=la,rows_B=lb,right_dim=d,active_factors=A0))
  basis=independent_basis(Q.tolist() if Q is not None else [x for M0 in branches for x in M0.tolist()])
  _,dual,r=kernel([list(v) for v in zip(*basis)]) if basis else (None,[list(map(int,np.eye(q)[l])) for l in range(q)],0)
  assert len(basis)==r
  C=BitBasis(m*n)
  for h,w in enumerate(W):
      assert C.insert(old.reduce(packd(w))[0],{h:1})[0]
  q0=len(T[0][k]);ds=sh[k:]+sh[:k];M,N,P0=ds; witness=[]
  for s in range(M):
    for t in range(N):
      A=packd({(t*P0+u)*(M*P0)+u*M+s:1 for u in range(P0)})
      r,_=old.reduce(A);z,g=C.reduce(r,{})
      assert z==(0,0)
      co=[-g.get(i,0)%3 for i in range(q)]
      for h in dual:
         z=sum(v*w for v,w in zip(co,h))%3
         if z:
           witness=[s,t,co,h,z];break
      if witness:break
    if witness:break
  report=dict(format=sh,mode=k,coset_dimension=q,source_rank=len(T),projective_counts=sizes if Q is not None else None,branch_counts=sizes if Q is None else None,
      surviving_span_dim=len(basis),surviving_span_basis=basis,orthogonality_witness=witness,cuts=cuts,
      scope='No integral decomposition of any length with every projected pair product in the same fixed rational span, if a witness is present.')
  with a.out.open('x') as q0:json.dump(report,q0,indent=2);q0.write('\n')
  print(report,flush=True)
if __name__=='__main__':main()
