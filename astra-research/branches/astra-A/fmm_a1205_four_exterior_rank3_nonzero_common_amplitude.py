"""Exact Schur rank-one residual computation on the affine chart common s != 0."""
import argparse,itertools,json,time
from pathlib import Path
import sympy as sp
P=argparse.ArgumentParser()
P.add_argument('--case',type=int,required=True)
P.add_argument('--tag',required=True)
P.add_argument('--seconds',type=int,default=30)
a=P.parse_args()
A=(json.load(open('FMM-A1203-four-exterior-two-quotient-pure-quartics-c0.json'))+
   json.load(open('FMM-A1203-four-exterior-two-quotient-pure-quartics-c12.json')))[a.case]
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
def rq(X):return sp.Matrix(X).applyfunc(sp.Rational)
E=sp.Matrix(G['lattice_basis']).T
D=rq(A['gauge']);d,e=15,11
assert D.cols==20
X=sp.symbols('y:'+str(D.cols));S,T=X[-2:];vs=list(X)
M=(E*D*sp.Matrix(X)).reshape(d,e)
I,J=[1,3],[6,10]
Q=M[I,J]
u=sp.expand(Q.det())
assert u and u.free_symbols=={S}
M=M.subs(S,1)
vs.remove(S)
p=M[I,J];z=sp.expand(p.det());assert z.is_Number and z
R=M-M[:,J]*p.adjugate()*M[I,:]/z
R=R[[i for i in range(d)if i not in I],[j for j in range(e)if j not in J]].applyfunc(sp.expand)
print('case',a.case,'pivot',u,'resid entries',sum(bool(f)for f in R),R.shape,flush=True)
rows=list(itertools.combinations(range(R.rows),2));cols=list(itertools.combinations(range(R.cols),2))
rem=[]
for i,j in rows:
    for k,l in cols:
        f=sp.expand(R[i,k]*R[j,l]-R[i,l]*R[j,k])
        if f:rem.append(f)
rem=list(dict.fromkeys(rem))
print('initial 2x2 polynomials',len(rem),flush=True)
steps=[];decision='open';deadline=time.monotonic()+a.seconds
while rem and time.monotonic()<deadline:
    A0=[]
    for f in rem:
        P0=sp.Poly(f,*vs)
        if P0.total_degree()==0:
            stop=f;decision='infeasible';break
        if P0.total_degree()==1:A0.append((len(P0.terms()),f))
    if decision!='open':break
    if not A0:break
    _,u=min(A0,key=lambda v:(v[0],str(v[1])))
    x=min(u.free_symbols,key=str);v=sp.solve(u,x)[0];assert x not in v.free_symbols
    vs.remove(x);steps.append([x,v])
    rem=[sp.expand(z.subs(x,v))for z in rem];rem=list(dict.fromkeys(z for z in rem if z))
    print('eliminate',x,'=',v,'remaining',len(rem),'vars',len(vs),flush=True)
if rem and decision=='open' and len(vs)<=12:
    gb=sp.groebner(rem,*vs,order='grevlex',domain=sp.QQ)
    print('groebner',list(gb),flush=True)
    if list(gb)==[1]:decision='infeasible'
elif not rem:decision='feasible'
print('decision',decision,'free',vs,flush=True)
with Path(f'FMM-A1205-four-exterior-s-nonzero-case{a.case}-{a.tag}.json').open('x')as file:
    json.dump(dict(case=a.case,steps=[[str(x),str(v)]for x,v in steps],decision=decision,
                   remaining=list(map(str,rem)),after_monic_pivot=str(u)),file,separators=(',',':'));file.write('\n')
