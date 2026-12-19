"""Exact anchor proof of low-rank compound commutator obstruction, two final Ballard cases."""
from pathlib import Path
src=Path('fmm_Ballard_final_three_commutator_Koszul_image.py').read_text();exec(src[:src.index('\nO=[]\n')])
from itertools import product,combinations,permutations,combinations_with_replacement
from math import lcm
from sympy import symbols,Poly,QQ,Matrix,groebner,factor_list
import argparse
pp=argparse.ArgumentParser()
pp.add_argument('--case',choices=('273','352'),required=True);pp.add_argument('--start',type=int,default=0);pp.add_argument('--stop',type=int,default=37)
pp.add_argument('--out',required=True);pp.add_argument('--cap',type=int,default=200);a=pp.parse_args()
H0=Path('fmm_Ballard_lowrank_span_power_fast.py').read_text()
exec('p=65521\ndef piv('+H0.split('def piv(')[1].split('def candidates')[0])
exec('def determinant_coeffs('+H0.split('def determinant_coeffs(')[1].split('O=[];tries=0')[0])
H1=Path('fmm_Ballard_nine_lowrank_locus.py').read_text().split('def classify(')[1].split('\nO={}')[0]
exec('def classify('+H1)
W0=wedge_template(6);H=Matrix.zeros(24)
for i in range(4):
 r=list(combinations(range(4),3)).index(tuple(x for x in range(4) if x!=i))
 H[r*6:(r+1)*6,i*6:(i+1)*6]=(-1)**i*Matrix.eye(6)
ix=a.case;ids=S[ix];mode=2 if ix=='273' else 0
A,B,C=make_terms(ids,mode,None);MM0=[B*Matrix.diag(*list(A[k,:]))*C.T for k in range(A.rows)]
pairs=list(combinations(range(4),2));QW=Q[:,0:0] if False else None
def rref_cols(M):return M[:,list(M.rref()[1])]
def matrix_data(M,N):
 b,c,n=M
 m=Matrix(N)
 scale=lcm(*(q.q for q in m))
 V=[[int(q*scale) for q in row] for row in m.tolist()]
 W=np.asarray([[q%65521 for q in row] for row in V],dtype=np.int64).reshape(c,b,n).transpose(1,0,2)
 G,mons,idx=determinant_coeffs(W,2);P,rp=piv(G);pr=[j for _,j in rp]
 def linear_product(a,b):
   return [int(a[i])*int(b[j])+(int(a[j])*int(b[i]) if i!=j else 0) for i,j in mons]
 def coef(i,j,k,l):
   t=linear_product(V[k*b+i],V[l*b+j]);p=linear_product(V[l*b+i],V[k*b+j])
   return [x-y for x,y in zip(t,p)]
 rows=[coef(*idx[j][0],*idx[j][1]) for j in pr]
 return mons,pr,rows,P,rp
def constraints(N,b,c):
 n=N.cols
 mons,pr,rows,P,rp=matrix_data((b,c,n),N)
 Xs=np.asarray(mons);V=[]
 for sz in (1,2,3):
  for ids0 in combinations(range(n),sz):
   for ee in product((-1,1),repeat=sz-1):
    q=np.zeros(n,dtype=np.int64);q[list(ids0)]=[1,*ee];V.append(q)
 V=np.asarray(V);Y=V[:,Xs[:,0]]*V[:,Xs[:,1]]*(1+(Xs[:,0]!=Xs[:,1]))[None,:]
 Z=Y.copy()%65521
 for i,(j,_) in enumerate(rp): Z[:,j:]=(Z[:,j:]-Z[:,j,None]*P[i,j:][None,:])%65521
 hits=np.flatnonzero(np.all(Z==0,axis=1));O=[]
 if not len(hits):return [],[]
 # Modular row independence for candidate functionals is only a sieve.
 VV=V[hits,:];_,pq=piv(VV);basis=[int(hits[j]) for _,j in pq];R=Matrix(rows).T
 for k in basis:
    q=V[k].tolist()
    try:co=R.gauss_jordan_solve(Matrix(Y[k,:].tolist()))[0]
    except ValueError:continue
    assert R*co==Matrix(Y[k,:].tolist())
    O.append(dict(l=q,cert={str(pr[j]):str(v) for j,v in enumerate(co) if v}))
 return [o['l'] for o in O],O
def parse_branches(E,x):
 O=[];log=[]
 for j in range(len(x)):
    su={x[i]:int(i==j) for i in range(j+1)}
    pr,cc=classify([Poly(f,*x).as_expr().xreplace(su) for f in E],x[j+1:])
    log.append(dict(j=j,branches=pr,calls=cc))
    for k in pr:
       vv={symbols(u):Poly(v,*x).as_expr() for u,v in k['subs'].items()}
       m=Matrix([vv.get(z,su.get(z,z)) for z in x])
       w=[symbols(v) for v in k['vars']]
       O.append(Matrix.hstack(m.subs({v:0 for v in w}),*(m.diff(v) for v in w)))
 return O,log
def finish(F,MM,side):
 X=F if side=='left' else H*F.T
 Q=Matrix.hstack(*X.T.nullspace()).T;E=Matrix.vstack(*(Q*T for T in W0));ip=list(E.rref()[1]);N=E[:,ip]
 b,c=Q.rows,len(W0)
 L,witness=constraints(N,b,c)
 Z=Matrix.hstack(*(Matrix(L).nullspace() if L else Matrix.eye(N.cols).columnspace()));V=N*Z;n=V.cols
 if n:
    mons,pr,rows,_,_=matrix_data((b,c,n),V)
    x=symbols('a:'+str(n));mmm=[x[i]*x[j] for i,j in mons]
    eq=[sum(int(q)*m for q,m in zip(rr,mmm) if q) for rr in rows]
    B,stats=parse_branches(eq,x)
 else:B=[];pr=[];stats=[]
 T=Matrix.vstack(*[(MM[i]*MM[j]-MM[j]*MM[i]) if side=='left' else (MM[i]*MM[j]-MM[j]*MM[i]).T for i,j in pairs])
 res=[];yes=True
 for Y in B:
    G=V*Y;W=rref_cols(Matrix.hstack(*(G[i*b:(i+1)*b,:] for i in range(c))))
    if not W.cols:continue
    g=Matrix.hstack(*W.T.nullspace()).T
    P=Matrix.vstack(*(g*Q*T0 for T0 in W0))
    VV=P.nullspace()
    ans=dict(envelope=W.cols,allowed=len(VV))
    if len(VV)>1:
       Z0=[[z[6*i:6*(i+1),:] for i in range(4)] for z in VV]
       R=Matrix([[(Z0[s][i][u] if v==j else -Z0[s][j][u] if v==i else 0)
          for s,v in product(range(len(Z0)),range(4))] for (i,j),u in product(pairs,range(6))])
       k,h=R.rank(),R.row_join(T).rank()
       ans.update(wedge_rank=k,augmented_rank=h)
       if k==h:yes=False
    res.append(ans)
 return dict(side=side,base_allow=24-len(ip),complement=ip,linear_cert=witness,remaining=n,
             rankone_minor_indices=pr,projective=stats,envelopes=res,proved=yes)
O=[]
for t in range(a.start,a.stop):
 v=[(t**d)%37 for d in range(5)];v=[x if x<=18 else x-37 for x in v]
 J=[Matrix([v])]+[Matrix.eye(5)[j,:] for j in range(1,5)]
 M0=[sum((u*q for u,q in zip(z,MM0)),Matrix.zeros(6)) for z in J]
 det=M0[0].det()
 if not det:
    print('skip',ix,t,'singular',flush=True);continue
 Ht=M0[0].inv();MM=[u*Ht for u in M0[1:]]
 F=native(6,(A,B,C));d=F.rank();assert d==(10 if ix=='352' else 9)
 sides=[]
 for side in (('right',) if ix=='352' else ('left','right')):
    s=finish(F,MM,side);sides.append(s)
    print(ix,t,side,'base_allow/remaining',s['base_allow'],s['remaining'],'envelopes',len(s['envelopes']),'proved',s['proved'],flush=True)
 O.append(dict(t=t,v=v,det=str(det),rank=d,sides=sides,proved=all(s['proved'] and s['base_allow']<2 for s in sides)))
 Path(a.out).write_text(json.dumps(dict(case=int(ix),ids=ids,mode=mode,anchors=O),indent=2))
