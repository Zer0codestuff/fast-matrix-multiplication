"""Complete row/column-preserving straight-line rank drops for a fixed common-factor grouped tensor (groups <=2)."""
from itertools import product,permutations
from collections import defaultdict,Counter
from pathlib import Path
import json,time,sys,hashlib
from flint import fmpq_mat,fmpq_poly
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack,shape_back
from F68_block_channel_transfer_scout import check_q
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,sha,replay,try_column,ys
from F04_materialize_grouped_outer import put
from F98_exceptional_receiver_cancel import E
from compose_E20_exact_rectangular import permute
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def constraint(A,n):
 if not A.nrows()or not A.ncols():return ()
 U,r=A.rref();return tuple(tuple(u)for u in U.tolist()[:r])
def mat(rows,n):return fmpq_mat(rows)if rows else fmpq_mat(0,n)
def aug(A,b):return fmpq_mat([x+y for x,y in zip(A.tolist(),b.tolist(),strict=True)])
def sol(A,b):
  v=try_column(A,b)
  if v is None:return None
  w=fmpq_mat(A.ncols(),1)
  for i,q in v:w[i,0]=q
  assert A*w==b
  return w
def interpolate(S):
 a=fmpq_poly();v=fmpq_poly([1])
 for j,t in enumerate(S):
    a+=v*((t-a(j))/v(j));v*=fmpq_poly([-j,1])
 return a
def solve_projective(A,B,a,b):
  """Some scalar pencil A*u+B*v, RHS a*u+b*v, with (u,v)≠(0,0)."""
  x=sol(B,b)
  if x is not None:return x
  m=min(A.nrows(),A.ncols()+1);tab=[]
  for t in range(m+1):
     F=A+t*B;v=a+t*b
     x=sol(F,v)
     if x is not None:return x
     G=aug(F,v);tab.append((F.rank(),G.rank(),G,t))
  r=max(h[0]for h in tab);g=max(h[1]for h in tab);assert g==r+1
  d=next(D for _,s,D,t in tab if s==g);I=ys(d)[:g];J=ys(cols(d,I).transpose())[:g]
  A0=rows(cols(aug(A,a),I),J);B0=rows(cols(aug(B,b),I),J)
  f=interpolate([(A0+t*B0).det()for t in range(g+1)]);assert f
  for t,k in f.roots():
      x=sol(A+t*B,a+t*b)
      if x is not None:return x
  return None

def terms_chart(T,q,K):
  s=sum(q[j]*q[(j+1)%3]for j in range(3));da=q[0]*q[1];db=q[1]*q[2];dc=q[2]*q[0]
  RA=rows(K,[i*s+j for i in range(len(T))for j in range(da)]);P0=null(RA);K=K*P0
  W=[next(x for x in A[0].entries()if x)for A in T];N=[A[0]/v for A,v in zip(T,W,strict=True)];temp=defaultdict(list)
  for i,A in enumerate(N):temp[tuple(A.entries())].append(i)
  G=list(temp.values());U=fmpq_mat([[N[x[0]].entries()[j] for x in G]for j in range(da)])
  M=[];basis=[]
  for g in G:
    L=fmpq_mat(db,dc)
    D=fmpq_mat(db*dc,K.ncols())
    for i in g:
       A,B,C=T[i];B0=B.entries();C0=C.entries()
       for j,v in enumerate(B0):
        for k,r in enumerate(C0):
         L[j,k]+=W[i]*v*r
         if not (v or r):continue
         for h in range(K.ncols()):
           D[j*dc+k,h]+=W[i]*(K[i*s+da+j,h]*r+v*K[i*s+da+db+k,h])
    M.append(L);basis.append(D)
  F=ys(fmpq_mat([r for A in basis for r in A.tolist()]));basis=[cols(A,F)for A in basis]
  return G,N,U,M,basis,K.ncols()

def exact_columns(Z,rr,cc):
  return [fmpq_mat([z[i*cc:(i+1)*cc]for i in range(rr)]) for z in Z.transpose().tolist()]

def run(path,axes,cap):
  t0=time.perf_counter();J=json.loads(Path(path).read_text());q=tuple(J['shape']);f=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source'];_,V=exported(f);T=unpack(q,V)
  n0=sum(q[j]*q[(j+1)%3]for j in range(3));n=len(T);Z=fmpq_mat(n*n0,len(J['tangent']))
  for j,A in enumerate(J['tangent']):
    for i,w in A:Z[i,j]=w
  D=[];best=63
  for axis in axes:
    Q=q[axis:]+q[:axis];T0=[a[axis:]+a[:axis]for a in T];D0=[q[j]*q[(j+1)%3]for j in range(3)];O=[0,D0[0],D0[0]+D0[1]]
    J0=[i*n0+O[j]+k for i in range(n)for j in [(axis+s)%3 for s in range(3)]for k in range(D0[j])]
    K=rows(Z,J0);G,N,U,M,V,r0=terms_chart(T0,Q,K);d=V[0].ncols();print('A axis',axis,'groups',len(G),'raw tangent',r0,'group-variation kernel dim',d,flush=True)
    rr,cc=M[0].nrows(),M[0].ncols();dM=[exact_columns(A,rr,cc)for A in V]
    for k in range(d):replay(U,M,[A+V[k]for A,V in zip(M,dM,strict=True)])
    A=[]
    for W,V0 in zip(M,dM,strict=True):
       L,R=rankfactor(W);P=null(L.transpose()).transpose();Q0=null(R)
       A.append((mat(constraint(fmpq_mat([(P*A).entries()for A in V0]).transpose(),d),d),mat(constraint(fmpq_mat([(A*Q0).entries()for A in V0]).transpose(),d),d)))
    memo=set();C0=[];ct=Counter()
    def dfs(X,mask):
       key=(sha(X),mask)
       if key in memo:return
       memo.add(key);ct['nodes']+=1
       if len(memo)>cap:return
       if not mask:C0.append(X);ct['leaf']+=1;return
       pick=None;bv=-1
       for i,AB in enumerate(A):
          if not mask>>i&1:continue
          a,b=[U*X for U in AB]
          if not any(a.entries())or not any(b.entries()):
            pick=(i,[X]);break
          L=null(a);R=null(b);q0,r0=L.ncols(),R.ncols()
          if not max(q0,r0):ct['zero']+=1;return
          z=max(q0,r0)
          if bv<0 or z<bv:
             bv=z;pick=(i,[X*C for C in (L,R)if C.ncols()])
       i,C=pick
       for Y in C:dfs(Y,mask^(1<<i))
    if d:dfs(E(d),(1<<len(A))-1)
    seen=set();cells=[]
    for X in C0:
       k=constraint(X.transpose(),d)
       if k not in seen:seen.add(k);cells.append(X)
    print('cells',axis,len(cells),ct,Counter(X.ncols()for X in cells),flush=True)
    out=dict(axis=axis,anchor=Q,groups=list(map(len,G)),variations=d,counts=ct,cells=len(cells),domains_by_dim=Counter(X.ncols()for X in cells),moves=[],complete=len(memo)<=cap)
    for k,X in enumerate(cells):
      for g,(M0,AB) in enumerate(zip(M,A,strict=True)):
         left=not any((AB[0]*X).entries());right=not any((AB[1]*X).entries());assert left or right
         D0=V[g]*X
         if not any(D0.entries()):continue
         S=exact_columns(D0,rr,cc);H=M0 if left else M0.transpose()
         if not left:S=[A.transpose()for A in S]
         L,R=rankfactor(H);r=L.ncols();assert r in (1,2),r
         J=ys(L.transpose());I=rows(L,J).inv();D1=[I*rows(A,J)for A in S]
         if r==1:x=sol(fmpq_mat([A.entries()for A in D1]).transpose(),fmpq_mat([[-a]for a in R.entries()]))
         else:
            B=[fmpq_mat([A.tolist()[i]for A in D1]).transpose()for i in range(2)];Q=[fmpq_mat([[-a]for a in t])for t in R.tolist()];x=solve_projective(*B,*Q)
         ct['pivots']+=1
         if x is None:continue
         y=X*x;Z0=[A+exact_columns(B*y,rr,cc)[0]for A,B in zip(M,V,strict=True)];replay(U,M,Z0);assert Z0[g].rank()<r
         now=sum(A.rank()for A in Z0);out['moves'].append(dict(cell=k,group=G[g],rank=now,variation=sha(y),changes=[(a,b.rank(),c.rank())for a,(b,c)in enumerate(zip(M,Z0,strict=True)) if b!=c]));print('rank drop',axis,g,now,flush=True)
         if now<best:
            h,Z1=shape_back(Q,Z0,G,N);h,Z1=permute((h,Z1),next(v for v in permutations(range(3))if tuple(h[j]for j in v)==(3,3,9)))
            assert check_q(h,unpack(h,Z1))
            dest=f'3x3x9_m{now}_Q_F196-groupwise-row-col.txt.gz';out['archive']=dest;out['archive_sha']=put(p/dest,h,now,iter(Z1));best=now
    D.append(out);(p/'F196-3x3x9-GROUPWISE-ROW-COLUMN-EXACT-LINE-SEARCH.json').write_text(json.dumps(dict(records=D,source=J['source'],seconds=time.perf_counter()-t0,scope='Assumes independently replayed complete F193 rational tangent basis and groups of original rank 1 or 2. Searches all groupwise fixed-row or fixed-column linear changes preserving full tensor with A frozen, up to indicated DFS cap. Rank2 cancellation is a complete projective affine pencil solve. Neither arbitrary linear lines with both factors moving per group nor general tensor rank lower.'),indent=2)+chr(10));print('end',out,flush=True)
if __name__=='__main__':run(sys.argv[1],list(map(int,sys.argv[2]))if len(sys.argv)>2 else [0],int(sys.argv[3])if len(sys.argv)>3 else 100000)
