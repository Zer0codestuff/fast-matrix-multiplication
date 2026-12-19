"""Rank-one projected exterior-image loci for the rank-10 compound commutator."""
from pathlib import Path
src=Path('fmm_Ballard_final_three_commutator_Koszul_image.py').read_text();exec(src[:src.index('\nO=[]\n')])
from math import lcm
from sympy import symbols,Poly,QQ,Matrix
from itertools import product,combinations,combinations_with_replacement,permutations
from itertools import islice
helper=Path('fmm_Ballard_lowrank_span_power_fast.py').read_text()
exec('p=65521\ndef piv('+helper.split('def piv(')[1].split('def candidates')[0])
exec('def determinant_coeffs('+helper.split('def determinant_coeffs(')[1].split('O=[];tries=0')[0])
ids=S['352'];A,B,C=make_terms(ids,0,None)
MM=[B*Matrix.diag(*list(A[k,:]))*C.T for k in range(A.rows)]
score=[]
for v in product((-1,0,1),repeat=5):
 if not any(v) or next(x for x in v if x)<0:continue
 T=sum((x*M for x,M in zip(v,MM)),Matrix.zeros(6));h=T.det()
 if h:
    u=next(i for i,x in enumerate(v) if x)
    score.append((abs(h),sum(x!=0 for x in v),list(v),u))
_,_,v,k=min(score)
J=[Matrix([v])]+[Matrix.eye(5)[i,:] for i in range(5) if i!=k]
F=native(6,(A,B,C));assert F.rank()==10
H=Matrix.zeros(24)
for i in range(4):
 r=list(combinations(range(4),3)).index(tuple(x for x in range(4) if x!=i))
 H[r*6:(r+1)*6,i*6:(i+1)*6]=(-1)**i*Matrix.eye(6)
W0=wedge_template(6)
results=[]
for tag,F0 in [('left',F),('right',H*F.T)]:
 Q=Matrix.hstack(*F0.T.nullspace()).T
 FF=Matrix.vstack(*(Q*D for D in W0));ip=list(FF.rref()[1]);assert len(ip)==23
 N=FF[:,ip];n=N.cols;b=Q.rows;c=len(W0)
 print(tag,'anchor',v,'ip',ip,flush=True)
 scale=lcm(*(g.q for g in N))
 M=np.array([[[int(N[j*b+i,t]*scale) for t in range(n)] for j in range(c)] for i in range(b)],dtype=np.int64)
 G,mons,locs=determinant_coeffs(M,2);P,rp=piv(G);I=[i for _,i in rp]
 JG=Matrix(G[I].tolist()).T
 print(tag,'minor span',len(I),'size',len(G),len(mons),flush=True)
 Qrs=[]
 def mon(u):return np.array([u[i]*u[j]*(1+(i!=j)) for i,j in mons],dtype=np.int64)
 V=[]
 for sz in (1,2,3):
  for ids0 in combinations(range(n),sz):
   for ee in product((-1,1),repeat=sz-1):
    q=np.zeros(n,dtype=np.int64);q[list(ids0)]=[1,*ee];V.append(q)
 V=np.asarray(V);Y=np.asarray([mon(q) for q in V]);Z=Y.copy()%p
 for i,(j,_) in enumerate(rp): Z[:,j:]=(Z[:,j:]-Z[:,j,None]*P[i,j:][None,:])%p
 for k in np.flatnonzero(np.all(Z==0,axis=1)):
    q=V[k].tolist()
    if Qrs and Matrix([x['linear'] for x in Qrs]+[q]).rank()==len(Qrs):continue
    try:c0=JG.gauss_jordan_solve(Matrix(Y[k,:].tolist()))[0]
    except ValueError:continue
    assert JG*c0==Matrix(Y[k,:].tolist())
    Qrs.append(dict(linear=q,cert={str(I[j]):str(x) for j,x in enumerate(c0) if x}))
 print(tag,'forced rankone linear equations',len(Qrs),'null',n-len(Qrs),flush=True)
 results.append(dict(side=tag,anchor=v,complement=ip,minor_span=len(I),constraints=Qrs,dimension_upper=n-len(Qrs)))
 Path('C-FMM-393-Ballard-352-wedge-quotient-rankone.json').write_text(json.dumps(results,indent=2))
