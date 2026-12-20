"""Attempt constructive rank-9 surgery using exact rank-one completion on saturated anchor quotients."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,random
from sympy import sympify

H=Path('fmm_Ballard_ten_degree45_slice_locus.py').read_text();i0=H.index("P=argparse.ArgumentParser()");exec(H[:i0]+H[H.index('F,U=seed()',i0):H.index('O={}\nfor')]);
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--source',default='C-FMM-546-Ballard-ten-anchor-square-scout.json');P.add_argument('--only',default='115,119');P.add_argument('--samples',type=int,default=5);P.add_argument('--cap',type=int,default=110);P.add_argument('--bases',type=int,default=18);a=P.parse_args();rng=random.Random(553)
def zero(b,c):return Matrix.zeros(b,c)
def ten_slices(z):
 m=z['mode'];C=z['coords'];ids=z['ids'];W=[terms[ids,j,:].T[C[j],:] for j in range(3)];A,B,C=[W[(m+j)%3] for j in range(3)];return [Matrix(t) for t in np.einsum('ir,jr,kr->ijk',A,B,C).tolist()]
def normalize(T,x,k):
 d=len(T);b,c=T[0].shape;X=sum((v*t for v,t in zip(x,T)),zero(b,c));I=list(X.T.rref()[1]);J=list(X.rref()[1]);
 if len(I)!=k:return None
 I0=[i for i in range(b) if i not in I];J0=[j for j in range(c) if j not in J];D=X[I,J].inv();L=(D*Matrix.eye(b)[I,:]).col_join(Matrix.eye(b)[I0,:]-X[I0,J]*D*Matrix.eye(b)[I,:]);R=Matrix.eye(c)[:,J].row_join(Matrix.eye(c)[:,J0]-Matrix.eye(c)[:,J]*D*X[I,J0]);W=[L*Q*R for Q in T];iv=next(i for i,v in enumerate(x) if v);K=([x]+[[int(j==i) for j in range(d)] for i in range(d) if i!=iv]);E=Matrix(K);Y=[sum((u*v for u,v in zip(q,W)),zero(b,c)) for q in K];assert Y[0]==Matrix.diag(Matrix.eye(k),zero(b-k,c-k))
 return L,R,E,Y

def observe(X,k):return [*list(X[:k,k:]),*list(X[k:,:])]
def quad(T,k):
 d=len(T);b,c=T[0].shape;X=symbols('q:'+str(d));W=sum((u*v for u,v in zip(X,T)),zero(b,c));
 Q=[]
 for U in (W[:,k:],W[k:,:]):
  for i,j in combinations(range(U.rows),2):
   for s,t in combinations(range(U.cols),2):
    g=(U[i,s]*U[j,t]-U[i,t]*U[j,s]).expand()
    if g and g not in Q:Q.append(g)
 return Q,X

def complete(v,Y,k):
 b,c=Y[0].shape;W=sum((u*t for u,t in zip(v,Y)),zero(b,c));D,E,F=W[:k,k:],W[k:,:k],W[k:,k:];G=zero(k,k)
 if any(F):
  i,j=next((i,j) for i,j in product(range(F.rows),range(F.cols)) if F[i,j]);G=D[:,j]*E[i,:]/F[i,j]
 elif any(D) and any(E):return None
 C=G.row_join(D).col_join(E.row_join(F));assert C.rank()==1
 return C

def slice_bases(T,Y,k,pool):
 d=len(T);b,c=T[0].shape;X=Y[0];skip=set();q0=list(range(len(pool)));common=0
 for try0 in range(a.bases):
  q=q0.copy()
  if try0:rng.shuffle(q)
  V=Matrix.hstack(*[Matrix(pool[j][0]) for j in q]);J=list(V.rref()[1]);assert len(J)==d-1
  K=tuple(sorted(q[j] for j in J))
  if K in skip:continue
  skip.add(K);V=V[:,J];V1=V.inv();F=[pool[q[j]][1] for j in J];S=[(Y[i]-sum((V1[j,i-1]*F[j] for j in range(len(F))),zero(b,c)))[:k,:k] for i in range(1,d)];
  if any(A*B!=B*A for A,B in combinations(S,2)):continue
  common+=1
  for _ in range(6):
   A=sum((rng.randint(-3,3)*t for t in S),zero(k,k));E=A.eigenvects();
   if len(E)!=k or any(not v.is_Rational for v,j,L in E):continue
   R=Matrix.hstack(*[L[0] for _,_,L in E]);L=R.inv();J0=[L*A*R for A in S];
   if any(x!=Matrix.diag(*x.diagonal()) for x in J0):continue
   return (V1,F,R,L,J0),len(skip),common
 return None,len(skip),common

def sample(z,T,x):
 d=len(T);b,c=T[0].shape;k=z['k'];R=normalize(T,x,k)
 if R is None:return {'discarded':'rank'}
 L,R,E,Y=R;Z=Matrix([observe(q,k) for q in Y[1:]])
 if Z.rank()!=d-1:return {'discarded':'nonconcise'}
 pol,xx=quad(Y[1:],k);stats=[];allpoints=[];pool=[];keys=set();closed=True
 for i in range(d-1):
  sub={v:int(j==i) for j,v in enumerate(xx[:i+1])};S=[q.subs(sub,simultaneous=True) for q in pol];G,count=classify(S,xx[i+1:]);stats.append((i,len(G),count,[a['tags'] for a in G]));
  for q in G:
   if q['tags']!='linear':closed=False;continue
   V=[sympify(q['subs'].get(str(e),sub.get(e,e))) for e in xx];W=tuple(symbols(t) for t in q['vars']);assert all(v.free_symbols<=set(W) for v in V)
   zero0={q:0 for q in W}; points=[q0 for q0 in product((0,-1,1),repeat=len(W))][:75];
   for z0 in points:
    s=dict(zip(W,z0));v=[u.subs(s,simultaneous=True) for u in V];t=tuple(v)
    if t in keys:continue
    keys.add(t);allpoints.append(v);C=complete(v,Y[1:],k)
    if C is not None:pool.append((v,C))
 r0=Matrix(allpoints).rank() if allpoints else 0;r=Matrix([u for u,f in pool]).rank() if pool else 0;data=dict(chart_stats=stats,atlas_complete=closed,partial_span=r0,completable_span=r,count=len(pool))
 if r<d-1:return data
 cert,n0,n1=slice_bases(T,Y,k,pool);data.update(tested_bases=n0,commuting_bases=n1)
 if cert:
  V1,F,P,Q,J0=cert;CL=[];Li=L.inv();Ri=R.inv();Ei=E.inv()
  for i,U in enumerate(F):
   i0,j0=next((i,j) for i,j in product(range(b),range(c)) if U[i,j]);A=Ei*Matrix([0,*list(V1[i,:])]);B=Li*U[:,j0];C=U[i0,:]*Ri/U[i0,j0];CL.append([list(A),list(B),list(C)])
  for i in range(k):
   A=Ei*Matrix([1,*[V[i,i] for V in J0]]);B=Li*Matrix([*list(P[:,i]),*[0]*(b-k)]);C=Matrix([[*list(Q[i,:]),*[0]*(c-k)]])*Ri;CL.append([list(A),list(B),list(C)])
  assert all(t==sum((u[0][j]*Matrix(u[1])*Matrix([u[2]]) for u in CL),zero(b,c)) for j,t in enumerate(T));data['exact_rank9_factors']=[[[str(s) for s in v] for v in u] for u in CL]
 return data

D=json.loads(Path(a.source).read_text());out={}
for ix,rr in D.items():
 if ix not in a.only.split(','):continue
 data=[];tries=0
 for z in rr:
  T=ten_slices(z);Q=sorted((q for q in z['samples'] if q['label']=='pass'),key=lambda q:(sum(int(t!=0) for t in q['x']),q['profile'][-2]));
  for q in Q[:a.samples]:
   y=[(v if v<=p//2 else v-p) for v in q['x']];w=sample(z,T,y);w.update(x=y,mode=z['mode'],coords=z['coords'],ids=z['ids']);data.append(w);print(ix,z['mode'],y,{k:v for k,v in w.items() if k not in ('coords','ids','x','mode','chart_stats','exact_rank9_factors')},flush=True);out[ix]=data;Path(a.out).write_text(json.dumps(out,indent=2));
   if 'exact_rank9_factors'in w:break
  if data and 'exact_rank9_factors'in data[-1]:break
