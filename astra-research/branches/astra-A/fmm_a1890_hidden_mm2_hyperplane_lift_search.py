"""Exact rational recovery of a ten-dyad span inside gauged hidden-MM2 eleven banks."""
from fmm_a1887_hidden_mm2_rank_one_extension_fibers import *
from fmm_a1885_hidden_strassen_gauge_contact_portfolio import inverse,sv
from fmm_a1373_bridge_local_flip_beam import factor_key
import random,time,numpy as np
from pathlib import Path
from fmm_a1237_portal_native_shears import ray

def cols(A):
 return [sp.Matrix([sp.Rational(x)for x in q])for q in A]
def asv(X):
 return {i:Q(str(v))for i,v in enumerate(X)if v}
def canonv(X):
 if not any(X):return ()
 q=next(x for x in X if x)
 return tuple(Q(str(x/q))for x in X)
def fit(k,form,samples,ctx,deadline):
 S,H,old,atoms,E,N,ax,G,fields=ctx
 a,b,c=ax;BB=E[1]+[N[0][1],N[2][1]];CC=E[2]
 P=[(column(BB,F[1]),column(CC,F[2]))for F in N]
 AL=span(S[i][a]for i in old);W=sp.zeros(24,len(AL))
 for i in old:
  aa,bb,cc=[column(L,S[i][h])for L,h in zip((AL,BB,CC),ax)]
  W+=sp.kronecker_product(bb,cc)*aa.T
 p,q,r=[G[i]for i in form]
 Mat=[(p.T@X@inverse(q).T,q.T@Y@inverse(r).T,inverse(p)@Z@r)for X,Y,Z in fields]
 Vec=[(sp.Matrix(list(map(int,B.ravel()))+[0,0]),sp.Matrix(list(map(int,C.ravel()))))for A,B,C in Mat]
 U=[[sp.kronecker_product(B,C)]for B,C in Vec]
 M=sp.Matrix.hstack(*[sp.kronecker_product(B[:4,0],C)for B,C in Vec]);assert M.rank()==7
 Q0=ker(M.T,16).T
 V0=sp.Matrix.hstack(*[Y[0]for Y in U],*[sp.kronecker_product(B,C)for B,C in P])
 I=list(V0.T.rref()[1]);assert len(I)==11
 L0=V0[I,:].inv()
 Wc=L0*W[I,:];assert V0*Wc==W
 projection=ker(Wc.T,11).T;assert projection.rows==3
 B0=[]
 for j in (0,1):
  U0,C0=P[2*j];U1,C1=P[2*j+1]
  L=[(1,0),(0,1),*samples.get(j,[])]
  for f,g in L:
   D=f*C0+g*C1
   Q1=sp.Matrix.hstack(*[Q0*sp.kronecker_product(sp.eye(4)[:,s],D)for s in range(4)])
   H0=Q0*(f*sp.kronecker_product(U0[:4,0],C0)/U0[4+j,0]+g*sp.kronecker_product(U1[:4,0],C1)/U1[4+j,0])
   r0=Q1.rank()
   if Q1.row_join(H0).rank()!=r0:continue
   BP,T=Q1.gauss_jordan_solve(H0);U0a=BP.subs(dict.fromkeys(T,0))
   Z=sp.Matrix([*list(U0a),int(j==0),int(j==1)])
   P0=[sp.kronecker_product(Z,D)]+[sp.kronecker_product(sp.Matrix([*list(x),0,0]),D)for x in Q1.nullspace()]
   U.append(P0)
   if f and g:B0.append([j,f,g,len(P0)])
 M=[L0*sp.Matrix.hstack(*Y)[I,:]for Y in U]
 Proj=[projection*X for X in M]
 Y={}
 for P0 in Proj:
  for c0 in range(P0.cols):
   z=P0[:,c0];key=canonv(z)
   if key:Y[key]=sp.Matrix(key)
 normals={}
 for a0,b0 in it.combinations(Y.values(),2):
  z=a0.cross(b0);key=canonv(z)
  if key:normals[key]=sp.Matrix([key])
 for u in it.product((-1,0,1),repeat=3):
  z=sp.Matrix(u);key=canonv(z)
  if key:normals[key]=sp.Matrix([key])
 best=0
 for n0 in normals.values():
  if time.monotonic()>deadline:break
  E0=[]
  for I0,L in zip(M,Proj):
   Q1=n0*L
   if not any(Q1):E0.extend([I0[:,i]for i in range(I0.cols)]);continue
   if I0.cols==1:continue
   m0=next(i for i in range(Q1.cols)if Q1[i])
   E0.extend([I0[:,j]-Q1[j]/Q1[m0]*I0[:,m0]for j in range(Q1.cols)if j!=m0])
  if len(E0)<10:continue
  C0=[];p0={}
  for y in E0:
   d=residue(asv(y),p0)
   if not d:continue
   i=min(d);p0[i]={k:q/d[i]for k,q in d.items()};C0.append(y)
  best=max(best,len(C0))
  if len(C0)!=10:continue
  Q1=sp.Matrix.hstack(*C0)
  V=V0*Q1;assert V.rank()==10
  A0=V.gauss_jordan_solve(W)[0];U0=[]
  for i,V0a in enumerate(V.T.tolist()):
   Z=sp.Matrix(6,4,V0a);j,l=next((x,y)for x,y in it.product(range(6),range(4))if Z[x,y])
   X=[v(AL,A0[i,:]),v(BB,Z[:,l]),v(CC,Z[j,:]/Z[j,l])]
   U0.append([X[ax.index(i)]for i in range(3)])
  assert tensor(U0)==tensor([S[i]for i in old]) and len(U0)==10
  label=dict(core=k,gauge=form,fibers=B0,normal=list(map(str,n0)),normals=len(normals))
  return U0,label
 return None,dict(core=k,gauge=form,fibers=B0,normals=len(normals),best=best)

def main():
 S,I,_,_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 base=tensor(S);A0=[];N=[]
 G=[np.array(x,dtype=np.int64).reshape(2,2)for x in it.product(range(-1,2),repeat=4)if next((a for a in x if a),0)==1 and abs(x[0]*x[3]-x[1]*x[2])==1]
 fields=[tuple(np.array(x,dtype=np.int64).reshape(2,2)for x in T)for T in strassen()]
 D=[]
 for k in range(3):
  old=H[k]+H[k+3];F=[[S[k0]for k0 in J]for J in (H[k],H[k+3])];d0=[len(span(X[j]for U in F for X in U))for j in range(3)];A=[d0.index(k)for k in (8,6,4)]
  atoms,(E,N,ax)=materialize(F,A);D.append((S,H,old,atoms,E,N,ax,G,fields))
 L=[]
 for p0 in (17,19,23):L.append({tuple(map(int,x.split()[1:]))for x in open(f'FMM-A1889-hidden-mm2-rational-fiber-prescreen-mod{p0}.txt')if x.startswith('hit')})
 Groups=co.defaultdict(lambda:co.defaultdict(set))
 for k,a,b,c,j,u,w in set.intersection(*L):Groups[k,a,b,c][j].add((u,w))
 rng=random.Random(1890);keys=list(Groups);rng.shuffle(keys);keys.sort(key=lambda t:(-len(Groups[t]), -sum(len(v)<3 for v in Groups[t].values())))
 deadline=time.monotonic()+145
 seen=set();R=[]
 for code in keys:
  if time.monotonic()>deadline:break
  k,*form=code
  choices={j:sorted(Z,key=lambda t:(abs(t[0])+abs(t[1]),t))[:7]for j,Z in Groups[code].items()}
  U0,z=fit(k,form,choices,D[k],deadline);R.append(z)
  if U0:
   Z=[X for j,X in enumerate(S)if j not in set(D[k][2])]+U0
   invariant=factor_key(Z)
   if invariant not in seen:
    seen.add(invariant)
    assert len(Z)==153 and tensor(Z)==base and m.brent(Z)==36**3
    name=f'FMM-A1890-hidden-mm2-new153-core{k}-{len(seen)}.json'
    m.dump_tape(name,Z,z)
    R[-1]['witness']=name
    print('EXACT alternate 153',name,z,flush=True)
  elif len(R)%10==0:print('gauges',len(R),'witnesses',len(seen),z,flush=True)
 with open('FMM-A1890-hidden-mm2-hyperplane-lift-search-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
