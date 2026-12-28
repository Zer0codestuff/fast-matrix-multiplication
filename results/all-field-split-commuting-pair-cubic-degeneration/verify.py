#!/usr/bin/env python3
import itertools,json
import core as c
from core import Field,poly,add,sub,neg,mul,prod,summ,val,shift,divexact,lab,weight

def eye(n):return [[(1,) if i==j else () for j in range(n)] for i in range(n)]
def zmat(n):return [[() for j in range(n)] for i in range(n)]
def madd(A,B):return [[add(x,y) for x,y in zip(a,b)]for a,b in zip(A,B)]
def msub(A,B):return [[sub(x,y) for x,y in zip(a,b)]for a,b in zip(A,B)]
def smul(s,A):return [[mul(s,x) for x in a]for a in A]
def mm(A,B):return [[summ(mul(A[i][k],B[k][j]) for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def mv(A,u):return [summ(mul(a,b) for a,b in zip(row,u)) for row in A]
def diag(a):return [[a[i] if i==j else () for j in range(len(a))]for i in range(len(a))]
def det(A):
 n=len(A)
 if n==0:return (1,)
 if n==1:return A[0][0]
 return summ(neg(prod(A[i][p[i]]for i in range(n))) if sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))%2 else prod(A[i][p[i]]for i in range(n)) for p in itertools.permutations(range(n)))
def krylov(A,u):
 cols=[u]
 for _ in range(1,len(A)):cols.append(mv(A,cols[-1]))
 return [list(row)for row in zip(*cols)]
def deg(A):return max((len(x)-1 for row in A for x in row),default=-1)
def degp(a):return len(a)-1
def mdiv(A,d):return [[divexact(x,d)for x in row]for row in A]
def mod0(A):return [[x[0] if x else 0 for x in row]for row in A]
def mpows(A,n):
 out=[eye(len(A))]
 for _ in range(1,n):out.append(mm(out[-1],A))
 return out

def build(delta):
 delta=sorted(delta,key=lambda a:(-sum(a),a))
 n=len(delta);idx={a:i for i,a in enumerate(delta)};A=zmat(n);B=zmat(n)
 for i,(x,y) in enumerate(delta):
  if (x+1,y)in idx:A[idx[(x+1,y)]][i]=(1,)
  if (x,y+1)in idx:B[idx[(x,y+1)]][i]=(1,)
 # Monomial multiplication in descending degree order: upper triangular.
 R0=madd(A,diag([lab(y+1)for x,y in delta]));u=[(1,)if x==0 else () for x,y in delta]
 return A,B,R0,u,delta
stats={'cases':0,'cyclic_scalar_tests':0,'regular_krylov_cells':0,'literal_commuting_cells':0,'determinant_cleared_cells':0,'rank_one_projector_minors':0,'literal_projector_eigen_cells':0,'actual_spectral_reconstruction_cells':0,'actual_constant_slice_cells':0,'valuation_pole_guards':0,'diagonal_distinct_pairs':0,'confluent_newton_actual_determinants':0,'weighted_chain_assignment_guards':0,'literal_lagrange_leading_identities':0,'balanced_label_denominator_guards':0,'cubic_valuation_selection_guards':0}
profiles=[]
for F in (Field(2),Field(3),Field(4,0b111),Field(5),Field(8,0b1011),Field(101)):
 c.F=F
 for delta in ([(0,0)],[(0,0),(1,0),(0,1)],[(0,0),(1,0),(0,1),(1,1)],[(0,0),(1,0),(2,0),(0,1),(1,1)],[(0,0),(1,0),(2,0),(0,1)],[(0,0),(1,0),(0,1),(0,2)]):
  A,B,R0,u,delta=build(delta);n=len(delta);N=n*(n-1)//2;I=eye(n);Z=zmat(n)
  assert all(not A[i][j]and not B[i][j]for i in range(n)for j in range(i));assert mm(A,B)==mm(B,A) and mm(A,R0)==mm(R0,A);stats['literal_commuting_cells']+=2*n*n
  chains=sorted(set(y for x,y in delta));sizes={y:sum(yy==y for x,yy in delta) for y in chains}
  candidates=[]
  for p in itertools.permutations(range(len(chains))):
   labels=dict(zip(chains,map(lab,p)))
   R=madd(A,diag([labels[y]for x,y in delta]));h=det(krylov(R,u))
   w=sum(sizes[i]*sizes[j]*val(sub(labels[i],labels[j])) for i,j in itertools.combinations(chains,2))
   assert h and val(h)==w
   stats['confluent_newton_actual_determinants']+=1
   candidates.append((w,R,h))
  w,R0,h=min(candidates,key=lambda x:x[0])
  assert 2*sum(x[0]for x in candidates)<=3*n*n*len(candidates)
  assert 2*w<=3*n*n;stats['weighted_chain_assignment_guards']+=2
  labels=[lab(j)for j in range(N+1)]; evaluations=[];denz=[]
  for j,z in enumerate(labels):
   Bp=madd(B,smul(z,R0));K=krylov(Bp,u);g=det(K)
   dz=prod(sub(z,zz)for i,zz in enumerate(labels)if i!=j)
   assert dz and val(dz)<=weight(N)<=2*N
   stats['balanced_label_denominator_guards']+=1
   evaluations.append((val(g),Bp,K,g));denz.append(dz);stats['cyclic_scalar_tests']+=1
  common=prod(denz)
  assert summ(mul(x[3],divexact(common,dz))for x,dz in zip(evaluations,denz))==mul(common,h)
  stats['literal_lagrange_leading_identities']+=1
  vg,Bp,K,g=min(evaluations,key=lambda x:x[0])
  assert g and vg<=w+weight(N);stats['cubic_valuation_selection_guards']+=1
  D0=max(0,deg(Bp));assert degp(g)<=N*D0
  f=[];Au=mv(A,u)
  for j in range(n):f.append(det([[Au[i] if h==j else K[i][h]for h in range(n)] for i in range(n)]))
  assert mv(K,f)==[mul(g,x)for x in Au];stats['regular_krylov_cells']+=n
  Pp=mpows(Bp,n)
  rhs=Z
  for j in range(n):rhs=madd(rhs,smul(f[j],Pp[j]))
  assert rhs==smul(g,A);stats['regular_krylov_cells']+=n*n
  H=smul(shift(g,D0+1),diag([lab(i)for i in range(n)]))
  Bpp=madd(Bp,H);D1=max(0,deg(Bpp));bet=[Bpp[i][i]for i in range(n)]
  assert len(set(bet))==n;stats['diagonal_distinct_pairs']+=n*(n-1)//2
  Ppp=mpows(Bpp,n);rhs=Z
  for j in range(n):rhs=madd(rhs,smul(f[j],Ppp[j]))
  App=mdiv(rhs,g);assert mm(App,Bpp)==mm(Bpp,App);stats['determinant_cleared_cells']+=n*n
  assert mod0(App)==mod0(A)and mod0(Bpp)==mod0(B);stats['actual_constant_slice_cells']+=2*n*n
  numer=[];den=[];ae=[]
  for i in range(n):
   P=I;dl=(1,)
   for j in range(n):
    if i!=j:P=mm(P,msub(Bpp,smul(bet[j],I)));dl=mul(dl,sub(bet[i],bet[j]))
   assert dl and val(dl)<=(n-1)*D1;stats['valuation_pole_guards']+=1
   assert val(dl)<=(n-1)*(D0+1+vg)+weight(n-1);stats['cubic_valuation_selection_guards']+=1
   for a,b in itertools.combinations(range(n),2):
    for r,s in itertools.combinations(range(n),2):assert mul(P[a][r],P[b][s])==mul(P[a][s],P[b][r]);stats['rank_one_projector_minors']+=1
   assert mm(Bpp,P)==smul(bet[i],P)
   v=();power=(1,)
   for fj in f:v=add(v,mul(fj,power));power=mul(power,bet[i])
   valA=divexact(v,g);assert mm(App,P)==smul(valA,P);stats['literal_projector_eigen_cells']+=2*n*n
   numer.append(P);den.append(dl);ae.append(valA)
  D=prod(den);rec=[Z,Z,Z]
  for i in range(n):
   pi=smul(divexact(D,den[i]),numer[i]);rec[0]=madd(rec[0],pi);rec[1]=madd(rec[1],smul(ae[i],pi));rec[2]=madd(rec[2],smul(bet[i],pi))
  assert rec==[smul(D,I),smul(D,App),smul(D,Bpp)];stats['actual_spectral_reconstruction_cells']+=3*n*n
  profiles.append({'field':F.q,'delta':delta,'D0':D0,'deg_g':degp(g),'v_g':vg,'v_h':w,'D1':D1,'max_den_valuation':max(map(val,den))});stats['cases']+=1
print(json.dumps({'counts':stats,'profiles':profiles,'total_checks':sum(stats.values()),'fixture':'actual confluent weighted valuations, balanced scalar selection and leading interpolation, Cramer, split projectors and leading slices'},sort_keys=True,separators=(',',':')))
