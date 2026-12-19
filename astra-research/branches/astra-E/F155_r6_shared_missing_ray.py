"""Complete rational common annihilator-ray pricing in the last r6 one-fixed-side cell."""
from pathlib import Path
from itertools import product,combinations
import json,time,sys
from flint import fmpq_mat,fmpq
from sympy import symbols,groebner,Rational,expand,Poly
from F123_r45_exact_singleton_atlas import spaces
from F40_cross_group_rank_substitution import cols,rows,sha,null,try_column
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F124_modular_pencil_price_floor import rowbasis,linear
from F120_exact_singleton_kill_cover import pair,matrix
p=Path(__file__).parent
def setcol(A,r,x):
 for i,v in enumerate(x.entries()):A[i,0]=v
def make_solution(A,b):
  if not A.nrows():return fmpq_mat(A.ncols(),1)
  t=try_column(A,b)
  if t is None:return None
  z=fmpq_mat(A.ncols(),1)
  for j,w in t:z[j,0]=w
  assert A*z==b
  return z

def affine_patches(M,w):
 d=w.nrows();k=len(M);hw=[V*w for V in M];k0=hw[0].nrows();q=[]
 for i in range(k0):
    a0=[U[i,0]for U in hw];j=next((k for k,t in enumerate(a0)if t),None)
    if j is None:continue
    V=M[j]/a0[j];L=[M[b]-a0[b]*V for b in range(len(M))if b!=j];X=symbols('x:'+str(len(L)))
    N=[[Rational(str(V[u,v]))+sum(Rational(str(B[u,v]))*x for B,x in zip(L,X,strict=True))for v in range(V.ncols())]for u in range(V.nrows())]
    polys={expand(N[i0][j0]*N[i1][j1]-N[i0][j1]*N[i1][j0])for i0,i1 in combinations(range(V.nrows()),2)for j0,j1 in combinations(range(V.ncols()),2)}-{0};pp=sorted(polys,key=str)
    if any(not t.free_symbols for t in polys):continue
    G=groebner(pp,*X,domain='QQ')if X else None;eq=[g.as_expr()for g in G.polys]if G is not None else []
    if eq and str(eq[0])=='1':continue
    assert all(Poly(z,*X).total_degree()==1 for z in eq),eq # exact affine in this r6 case
    A=C([[z.coeff(x)for x in X]for z in eq])if eq else fmpq_mat(0,len(X));B=C([[-z.subs(dict.fromkeys(X,0))]for z in eq])if eq else fmpq_mat(0,1)
    K=null(A);x=make_solution(A,B);assert x is not None
    F0=fmpq_mat([L[k].tolist()[i]for k in range(len(X))]) if X else fmpq_mat(0,d);s0=fmpq_mat([V.tolist()[i]])+x.transpose()*F0;F=K.transpose()*F0
    assert (s0*w)[0,0]==1 and not any((F*w).entries());C0=null(F).transpose();d0=C0*s0.transpose()
    q.append(dict(row=i,eq=[str(x)for x in eq],constant=sha(s0),directions=sha(F),constraints=C0,rhs=d0))
 return q

def run():
 r=6;F=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'];X0=F[0]['source'];q=tuple(X0['shape']);file=X0['source'];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};A=[tuple(C(V.tolist())for V in W)for W in outer_read(q,DB[file])];assert check_q(q,A);S=[next(x for x in U[0].entries()if x)for U in A];G0=X0['group_tags'];idx=[i for i,G in enumerate(G0)if len(G)==1];T=[G0[i][0]for i in idx];NG=[G for G in G0 if len(G)>1];ig=[i for i,G in enumerate(G0)if len(G)>1];d=q[2];t=time.perf_counter();P=table();L,X,LB=spaces([A[k][1]for k in T],d,d-r);R,Y,RB=spaces([A[k][2].transpose()for k in T],d,d-r)
 C0=json.loads((p/'F154-R45-EXACT-PAIRED-PALETTE-PRICE-FLOOR-r6.json').read_text());Prior={(z['left'],z['right']):z for z in C0['profile_floors']};J=[];cuts=[]
 H=C0['fixtures'];assert [z['floor']for z in H]==[45990,44981];U=next(z for z in Prior.values()if z['prices'][1]<45069);i,j=U['left'],U['right'];x,y=X[i],Y[j];assert x.ncols()==r and y.ncols()==r+1
 w=null(x.transpose()*y);assert w.ncols()==1;V=[]
 gmin=[(g['ambient_rank'],g['maximum_paired_rank_drop'])for g in U['cert']];assert gmin==[(3,1),(3,1),(3,0),(3,1),(3,1),(3,0)]
 for G in NG:
    B=[S[k]*(A[k][1]*x) for k in G];T=[A[k][2].transpose()*y for k in G]
    R0=rowbasis(fmpq_mat([U.entries()for U in B]).transpose());G=linear(T,R0);E0=rowbasis(fmpq_mat([M.entries()for M in G]))
    L0=[fmpq_mat([list(l[k:k+y.ncols()])for k in range(0,len(l),y.ncols())])for l in E0.tolist()]
    Z=affine_patches(L0,w);V.append(Z)
 mask=LB[i]|RB[j];low=tuple(1-((mask>>idx.index(g))&1) if g in idx else -1 for g in range(len(G0)));lo,hi=10,2
 Pr=[[P[tuple(sorted((6,24,len(g)*lo+hi*k)))]for k in range(len(g)+1)]for g in G0];best=None;bd=10**100;Pm=[]
 for np in range(5):
   for ix in combinations((0,1,3,4),np):
      act0=list(low)
      for j0,g in enumerate(ig):act0[g]=2 if j0 in ix else 3
      pr=sum(Pr[g][v]for g,v in enumerate(act0));
      if pr>=bd:continue
      sep=[]
      for Z0 in product(*(V[i0]for i0 in ix)):
        L1=fmpq_mat(w.transpose().tolist()+[x for z0 in Z0 for x in z0['constraints'].tolist()]);R1=fmpq_mat([[1]]+[x for z0 in Z0 for x in z0['rhs'].tolist()]);v=make_solution(L1,R1)
        if v is None:
           sep.append(dict(vacuous=True,rows=L1.nrows(),matrix_rank=L1.rank(),augmented_rank=fmpq_mat([a+b for a,b in zip(L1.tolist(),R1.tolist(),strict=True)]).rank()));continue
        X0,Y0=x,y*null(v.transpose());pa=pair(X0,Y0,r);assert pa is not None
        a,b=pa;M=matrix(A,a,b,G0,S);w0=[m.rank()for m in M];
        assert all(w0[ig[k]]<=2 for k in ix)
        # Exact additional singleton zeros in the chosen plane may make the actual price smaller.
        s0=sum(Pr[g][v]for g,v in enumerate(w0));K0=null(b);D0=fmpq_mat([a+b for a,b in zip(a.tolist(),K0.tolist(),strict=True)])
        if s0<bd:bd=s0;best=dict(cost=s0,hist=w0,G=sha(D0),cut=list(range(r)))
        sep.append(dict(vacuous=False,actual_price=s0,desired_groups=[ig[x]for x in ix],gauge=sha(D0),actual_ranks=w0))
      Pm.append(dict(rank_loss_groups=[ig[x]for x in ix],relaxed_price=pr,checks=sep))
 O=dict(shape=[12,96,82],r=6,base=10,high=2,left=U['left'],right=U['right'],pairing_radical=sha(w),proof='Each paired missing ray normalized by w to value 1; each drop patch gives an exact affine set of normalized rays. Simultaneous drops iff affine systems meet. Every singleton saturation case apart from this has F154 price≥45069; this cell permits exact group pricing.',H=H,best=best,checks=Pm,terms=[dict(group=g,patches=[{k:v if k not in ('constraints','rhs')else sha(v)for k,v in z.items()}for z in Z])for g,Z in zip(ig,V,strict=True)],seconds=time.perf_counter()-t)
 print({k:v if k not in ('checks','terms')else len(v)for k,v in O.items()},flush=True);(p/'F155-R45-R6-SHARED-MISSING-RAY-CERTIFICATE.json').write_text(json.dumps(O,indent=2)+chr(10))
if __name__=='__main__':run()
