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
orig_rows=[i for i in range(d)if i not in I];orig_cols=[j for j in range(e)if j not in J]
plist=[]
for i,j in itertools.combinations(orig_rows,2):
    for k,l in itertools.combinations(orig_cols,2):
        f=sp.expand(R[i,k]*R[j,l]-R[i,l]*R[j,k])
        if f:plist.append(([i,j],[k,l],f))
vs=[x for x in X if x!=S]
steps=[]
while plist:
    cand=[]
    for r,c,f in plist:
        m=sp.Poly(f,*vs)
        if m.total_degree()==0:
            stop=[r,c,str(f)];break
        if m.total_degree()==1:cand.append((len(m.terms()),str(f),r,c,f))
    else:
        assert cand
        _,_,r,c,f=min(cand)
        x=min(f.free_symbols,key=str);v=sp.solve(f,x)[0]
        steps.append([r,c,str(x),str(v),str(f)])
        vs.remove(x)
        plist=[(r,c,sp.expand(f.subs(x,v)))for r,c,f in plist]
        plist=[(r,c,f)for r,c,f in plist if f]
        continue
    break
else:raise AssertionError
print(a.case,'linear substitutions',steps,'nonzero residual minor',stop,flush=True)
with Path(f'FMM-A1206-four-exterior-rank3-small-Schur-case{a.case}-{a.tag}.json').open('x')as file:
    json.dump(dict(case=a.case,pivot=[I,J],steps=steps,constant_minor=stop),file,separators=(',',':'));file.write(chr(10))
