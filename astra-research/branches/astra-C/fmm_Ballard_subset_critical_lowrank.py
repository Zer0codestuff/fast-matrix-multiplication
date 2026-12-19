"""Exact low-rank slice-span tests for a CP rank target."""
from pathlib import Path
from itertools import product,combinations
from sympy import Matrix,eye,symbols,Poly,groebner,factor_list,zeros
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse, json,random
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--source',required=True);P.add_argument('--seedfile')
P.add_argument('--max-minor',type=int,default=3);P.add_argument('--min-dim',type=int,default=1)
a=P.parse_args()
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
    for w in range(3):
        for v in uu:
            terms.append([v[(j-w)%3].tolist() for j in range(3)])
if a.seedfile:
    S=[list(map(int,l.split())) for l in Path(a.seedfile).read_text().splitlines()]
    terms=[[q[1:],S[S[q[0]][0]][1:],S[q[0]][1:]] for q in S]
records=json.loads(Path(a.source).read_text())['survivors']
def lowrank_span(S,u,k):
    n=len(S);b,c=S[0].shape
    coeffs={}
    for r0 in combinations(range(b),k):
      for c0 in combinations(range(c),k):
        f=Poly(Si[list(r0),list(c0)].det(method='domain-ge'),*u,domain='QQ')
        if not f.is_zero:
            g=f.monic().as_expr()
            coeffs[g]=True
    R=[];H=zeros(n,0)
    for h in range(n):
        xx=dict((u[i],0) for i in range(h))|{u[h]:1}
        xxvar=u[h+1:]
        qs=[f.subs(xx,simultaneous=True) for f in coeffs]
        Z0=[];code=None;n_l=0
        if not xxvar:
            if all(g==0 for g in qs):
                v=[1]
                for n0 in range(h):v.insert(0,0)
                H=H.row_join(Matrix(v));code='point'
            else:code='empty'
        else:
            G=groebner(qs,*xxvar,domain='QQ')
            if list(G)==[1]:code='empty'
            else:
                J=[]
                for pol in G:
                    q0=Poly(pol,*xxvar,domain='QQ')
                    if q0.total_degree()==1:J.append(q0.as_expr())
                    else:
                        p,f=factor_list(q0.as_expr(),*xxvar)
                        if len(f)==1 and Poly(f[0][0],*xxvar,domain='QQ').total_degree()==1:J.append(f[0][0])
                A=Matrix([[f.coeff(u[j]) if j>h else (f.subs(dict((u[i],0) for i in range(h+1,n))) if j==h else 0) for j in range(n)] for f in J]+eye(n)[:h,:].tolist())
                if h==0 and not J:A=zeros(0,n)
                N=Matrix.hstack(*A.nullspace())
                H=H.row_join(N)
                code='nonempty-upperbound';n_l=N.cols
                Z0=list(map(str,J))
        R.append(dict(chart=h,status=code,linear=Z0,dims_upper=n_l))
    return H,R
O=[]
for rr in records:
 ids=rr['ids'];r=rr['goal']
 if 'result' in rr and rr['result'].get('lower_bound',0)>r:continue
 V=[Matrix([terms[t][i] for t in ids]).T for i in range(3)]
 W=[v[list(v.T.rref()[1]),:] for v in V]
 dims=[w.rows for w in W]
 zh=[]
 for m in range(3):
    if dims[m]>r or dims[m]<a.min_dim:continue
    k=r-dims[m]+2
    if k>a.max_minor:continue
    A,B,C=[W[(m+j)%3] for j in range(3)]
    S=[B*Matrix.diag(*A.row(i))*C.T for i in range(A.rows)]
    u=symbols('a:'+str(dims[m]));Si=sum((x*M for x,M in zip(u,S)),start=zeros(B.rows,C.rows))
    assert Matrix([list(q) for q in S]).rank()==dims[m]
    H,J=lowrank_span(S,u,k)
    h=H.rank()
    print(ids,dims,'mode',m,'rank',k-1,'slice span ≤',h,flush=True)
    zh.append(dict(mode=m,span=h,target_dim=dims[m],minor_size=k,lowrank_loci=J,span_basis=[w.T.tolist()[0] for w in H.columnspace()]))
    if h<dims[m]:break
 O.append(dict(ids=ids,dims=dims,goal=r,checks=zh,exclude=any(z['span']<z['target_dim'] for z in zh)))
 Path(a.out).write_text(json.dumps(O,default=str,indent=2))
