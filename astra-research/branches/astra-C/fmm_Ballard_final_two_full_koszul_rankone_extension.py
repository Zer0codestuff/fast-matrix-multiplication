"""Anchor-free side obstruction in the full 5-dimensional Koszul image."""
from pathlib import Path
src=Path('fmm_Ballard_nine_locus_cover.py').read_text();src=src[src.index('from pathlib'):src.index('def attempt(')].replace("P.add_argument('--out',required=True);P.add_argument('--only',default='*');a=P.parse_args()","");exec(src)
from math import lcm
from itertools import product,combinations,permutations,combinations_with_replacement
from sympy import symbols,Poly,QQ,Matrix,groebner,factor_list
import numpy as np,argparse
P=argparse.ArgumentParser();P.add_argument('--case',choices=('273','352'),required=True);P.add_argument('--out',required=True);P.add_argument('--cap',type=int,default=200);a=P.parse_args()
helper=Path('fmm_Ballard_lowrank_span_power_fast.py').read_text()
exec('p=65521\ndef piv('+helper.split('def piv(')[1].split('def candidates')[0])
exec('def determinant_coeffs('+helper.split('def determinant_coeffs(')[1].split('O=[];tries=0')[0])
helper=Path('fmm_Ballard_nine_lowrank_locus.py').read_text().split('def classify(')[1].split('\nO={}')[0]
exec('def classify('+helper)
def matrix_data(M,N,U):
 b,c,n=M
 assert U.rows==30 and U.cols==n
 mm=Matrix(N);scale=lcm(*(q.q for q in mm));V=[[int(q*scale) for q in row] for row in mm.tolist()]
 W=np.asarray([[q%65521 for q in r] for r in V],dtype=np.int64).reshape(c,b,n).transpose(1,0,2)
 G,mons,idx=determinant_coeffs(W,2)
 scale2=lcm(*(q.q for q in U));VV=[[int(q*scale2) for q in r] for r in U.tolist()]
 W2=np.asarray([[q%65521 for q in r] for r in VV],dtype=np.int64).reshape(5,6,n)
 G2,mons2,idx2=determinant_coeffs(W2,2);assert mons==mons2
 P,rp=piv(np.vstack((G,G2)));pr=[j for _,j in rp]
 def linear_product(a,b):
   return [int(a[i])*int(b[j])+(int(a[j])*int(b[i]) if i!=j else 0) for i,j in mons]
 def coef(i,j,k,l,V,b,c,flip):
   if flip:i,j,k,l=k,l,i,j
   t=linear_product(V[k*b+i],V[l*b+j]);p=linear_product(V[l*b+i],V[k*b+j])
   return [x-y for x,y in zip(t,p)]
 rows=[coef(*idx[j][0],*idx[j][1],V,b,c,False) if j<len(idx) else coef(*idx2[j-len(idx)][0],*idx2[j-len(idx)][1],VV,6,5,True) for j in pr]
 return mons,pr,rows,P,rp
ix=a.case;ids=load('C-FMM-392-Ballard-nine-verified-coverage.json')['case_ids'][ix];m=2 if ix=='273' else 0
A,B,C=make_terms(ids,m,None)
n=6;nA=5
I0=list(combinations(range(5),2));J0=list(combinations(range(5),3))
Y=[B*Matrix.diag(*list(A[k,:]))*C.T for k in range(5)]
F=Matrix.zeros(60)
for i,I in enumerate(I0):
 for j in range(5):
    if j in I:continue
    z=J0.index(tuple(sorted((*I,j))));s=(-1)**sum(t<j for t in I)
    F[z*n:(z+1)*n,i*n:(i+1)*n]=s*Y[j]
print(ix,'Koszul rank',F.rank(),flush=True)
HH=Matrix.zeros(60)
for i,I in enumerate(I0):
 J=tuple(j for j in range(5) if j not in I)
 s=(-1)**sum(x>y for x in I for y in J)
 u=J0.index(J);HH[u*n:(u+1)*n,i*n:(i+1)*n]=s*Matrix.eye(6)
W0=[]
for I in I0:
 P0=Matrix.zeros(60,30)
 for j in range(5):
    if j in I:continue
    z=J0.index(tuple(sorted((*I,j))));s=(-1)**sum(t<j for t in I)
    P0[z*n:(z+1)*n,j*n:(j+1)*n]=s*Matrix.eye(6)
 W0.append(P0)
def span_rows(X):return X[:,list(X.rref()[1])]
def rank1_span(U):
 if U.cols==0:return U
 n=U.cols;x=symbols('a:'+str(n));Y=U*Matrix(x);A=Matrix(5,6,list(Y))
 eq=[(A[i,k]*A[j,l]-A[j,k]*A[i,l]).expand() for i,j in combinations(range(5),2) for k,l in combinations(range(6),2)]
 out=[]
 for k in range(n):
    su={x[i]:int(i==k) for i in range(k+1)}
    cs,_=classify([e.xreplace(su) for e in eq],x[k+1:])
    for s in cs:
       vv={symbols(u):Poly(v,*x).as_expr() for u,v in s['subs'].items()}
       m=Matrix([vv.get(y,su.get(y,y)) for y in x]);w=[symbols(v) for v in s['vars']]
       out.append(U*Matrix.hstack(m.subs({v:0 for v in w}),*(m.diff(v) for v in w)))
 return span_rows(Matrix.hstack(*out)) if out else Matrix.zeros(30,0)
O=[]
for side in ('left','right'):
 F0=F if side=='left' else HH*F.T
 X=Matrix.hstack(*F0.T.nullspace()).T
 D=Matrix.vstack(*(X*K for K in W0));b=X.rows;c=len(W0);n=30
 T=Matrix.vstack(*Y) if side=='left' else Matrix.vstack(*(Z.T for Z in Y))
 K0=Matrix.hstack(*D.nullspace()) if D.nullspace() else Matrix.zeros(30,0)
 K0_full=K0.cols;K0=rank1_span(K0)
 print(side,'rank0 allowable',K0_full,'rank1 span',K0.cols,'aug',K0.row_join(T).rank(),flush=True)
 mons,pr,rows,P,rp=matrix_data((b,c,n),D,Matrix.eye(30))
 print(side,'quadratic span',len(pr),flush=True)
 V=[]
 for sz in (1,2,3):
  for ids0 in combinations(range(n),sz):
   for ee in product((-1,1),repeat=sz-1):
    q=np.zeros(n,dtype=np.int64);q[list(ids0)]=[1,*ee];V.append(q)
 V=np.asarray(V);M0=np.asarray(mons);Y0=V[:,M0[:,0]]*V[:,M0[:,1]]*(1+(M0[:,0]!=M0[:,1]))[None,:]
 Z=Y0.copy()%65521
 for i,(j,_) in enumerate(rp): Z[:,j:]=(Z[:,j:]-Z[:,j,None]*P[i,j:][None,:])%65521
 hits=np.flatnonzero(np.all(Z==0,axis=1));data=[]
 if len(hits):
    VV=V[hits,:];_,pq=piv(VV);basis=[int(hits[j]) for _,j in pq];R=Matrix(rows).T
    for k in basis:
       q=V[k].tolist()
       try:co=R.gauss_jordan_solve(Matrix(Y0[k,:].tolist()))[0]
       except ValueError:continue
       assert R*co==Matrix(Y0[k,:].tolist())
       data.append(dict(l=q,cert={str(pr[j]):str(v) for j,v in enumerate(co) if v}))
 U=Matrix.hstack(*(Matrix([r['l'] for r in data]).nullspace() if data else Matrix.eye(30).columnspace()));V0=D*U;n=V0.cols
 print(side,'degree2 restrictions',len(data),'remaining',n,flush=True)
 mons,pr,rows,_,_=matrix_data((b,c,n),V0,U);x=symbols('a:'+str(n));mmm=[x[i]*x[j] for i,j in mons]
 eq=[sum(int(q)*m for q,m in zip(rr,mmm) if q) for rr in rows]
 ans=[];strata=[]
 for j in range(len(x)):
    su={x[i]:int(i==j) for i in range(j+1)}
    pr0,cc=classify([Poly(f,*x).as_expr().xreplace(su) for f in eq],x[j+1:])
    strata.append(dict(j=j,branches=pr0,calls=cc))
    print(side,'chart',j,'components',len(pr0),'calls',cc,flush=True)
    for k in pr0:
       vv={symbols(u):Poly(v,*x).as_expr() for u,v in k['subs'].items()}
       m=Matrix([vv.get(z,su.get(z,z)) for z in x]);w=[symbols(v) for v in k['vars']]
       e=V0*Matrix.hstack(m.subs({v:0 for v in w}),*(m.diff(v) for v in w))
       E=span_rows(Matrix.hstack(*(e[i*b:(i+1)*b,:] for i in range(c))))
       if not E.cols:continue
       G=Matrix.hstack(*E.T.nullspace()).T
       P0=Matrix.vstack(*(G*X*T0 for T0 in W0))
       W=Matrix.hstack(*P0.nullspace()) if P0.nullspace() else Matrix.zeros(30,0)
       wl=W.cols;W=rank1_span(W)
       r=dict(envelope=E.cols,allowed=wl,span_rankone=W.cols,augmented=W.row_join(T).rank())
       ans.append(r);print(side,r,flush=True)
 ans0=dict(side=side,rank0=K0.cols,rank0_aug=K0.row_join(T).rank(),linear=data,remaining=n,minor_indices=pr,strata=strata,options=ans)
 ans0['all_line_extensions_fail']=ans0['rank0']<ans0['rank0_aug'] and all(z['span_rankone']<z['augmented'] for z in ans)
 O.append(ans0);print(ix,side,'all_line_extensions_fail',ans0['all_line_extensions_fail'],flush=True)
 Path(a.out).write_text(json.dumps(dict(case=int(ix),ids=ids,mode=m if False else (2 if ix=='273' else 0),koszul_rank=F.rank(),sides=O),indent=2))
