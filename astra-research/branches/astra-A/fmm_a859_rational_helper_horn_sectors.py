"""Characteristic-zero kernel saturation under exact split-sector implications."""
import collections,itertools,json,sys
s=open('fmm_a851_rational_helper_additivity.py').read().split('out={}')[0];exec(s)
F=open('FMM-A858-rational-width4-unpeelable-summary.log').read().splitlines();assert F[-1].startswith('FINAL complete')
H=[tuple(map(int,x.split()[1:]))for x in F if x.startswith('open ')];assert len(H)==69
B0=[]
for k in range(3):
 R=sp.Matrix([A[k][j]for j in I]);J=R.T.rref()[1]
 B0.append(R[list(J),:])
def mat_coords(S,k):
 Z=sp.Matrix([A[k][i]for i in S]);U=B0[k].col_join(Z);J=U.T.rref()[1]
 Q=U[list(J),:];d=B0[k].rows;assert Q[:d,:]==B0[k]
 V=Q.T.gauss_jordan_solve(Z.T)[0].T
 return d,V
def retract(V,d,S):
 q=V.cols-d;Y=V[list(S),:d];Z=V[list(S),d:]
 if not S:return V[:,:d]
 if Z.row_join(Y).rank()!=Z.rank():return None
 G,psi=Z.gauss_jordan_solve(-Y);G=G.subs({v:0 for v in G.free_symbols})
 W=V[:,:d]+V[:,d:]*G;assert not any(W[list(S),:])
 return W
def sector(K,Ao,Cp,Cr,h):
 if not Ao.cols or not K.nullspace():return []
 ann=K.nullspace();L=[]
 for j in ann:
  W=sp.diag(*list(j))*Cp
  L.extend((W.T*Ao).tolist())
 E=sp.Matrix(L);F=[]
 for v in E.nullspace():
  q=Ao*v
  for u in (sp.diag(*list(q))*Cr).T.tolist():F.append(u)
 return F
def rc(S):
 N=[mat_coords(S,k)for k in range(3)];h=len(S);out=[]
 for b,(d,W) in enumerate(N):
  Z=W[:,d:].T.nullspace()
  if len(Z)!=1:continue
  z=Z[0];b0=W[:,:d].T*z
  K=sp.zeros(0,h) if any(b0)else z.T
  C0=[];a,c=[k for k in range(3)if k!=b]
  u,A1=N[a];v,C1=N[c]
  for mask in range(1<<h):
   Q=[j for j in range(h)if mask>>j&1];U=[j for j in range(h)if not mask>>j&1]
   X=retract(A1,u,Q);Y=retract(C1,v,U)
   if X is not None and Y is not None:C0.append((mask,X,Y))
  cert=[]
  while True:
   t0=K.rows;D=[]
   for mask,X,Y in C0:
    for side,Q,R0,R1 in [(a,A1[:,u:],Y,C1),(c,C1[:,v:],X,A1)]:
     V=sector(K,Q,R0,R1,h)
     if V:D.extend(V)
   if not D:break
   R,J=K.col_join(sp.Matrix(D)).rref();K=R[:len(J),:]
   if K.rows==t0:break
   cert.append(dict(rank=K.rows,rows=K.tolist()))
   if any(b0) and K.col_join(z.T).rank()==K.rows:break
  W=any(b0)and K.col_join(z.T).rank()==K.rows
  out.append(dict(mode=b,relation=list(z),constant=list(b0),valid_splits=len(C0),
       forced_kernel=K.tolist(),branch_steps=cert,excluded=bool(W)))
  if W:return True,out
 return False,out
out=collections.defaultdict(list);counts=collections.Counter()
for S in H:
 assert check(S)[0]!='peel'
 r=check(S)
 if r[0]=='batch':out['batch'].append([S,r[1]]);continue
 b,W=rc(S);out['horn_closed'if b else 'open'].append(dict(helpers=S,profiles=W))
for k,L in out.items():print(k,len(L),flush=True)
for C in out['open']:
 print('open',C['helpers'],[(j['mode'],j['valid_splits'],len(j['forced_kernel']))for j in C['profiles']],flush=True)
with open('FMM-A859-rational-helper-horn-sectors.json','x')as f:
 json.dump(dict(packet=I,result=out),f,indent=2,default=str);f.write('\n')
