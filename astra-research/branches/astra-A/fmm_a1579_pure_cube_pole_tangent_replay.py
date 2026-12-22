"""Recompute the pivot derivative and leading factorization by exact numeric matrix samples."""
from pathlib import Path
from flint import fmpq_mat,fmpq
import sympy as sp
import itertools as it,json
from fmm_a1527_exact_completion_coordinates import exact
def main():
 H=exact();del H[(9,9,9)]
 records=json.loads(Path('FMM-A1578-pure-cube-pole-tangent-certificate-result.json').read_text())
 assert len(records)==3
 X=sp.symbols('p q r');R=[]
 for d in records:
    h=d['h'];axes=[h,(h+1)%3,(h+2)%3]
    M=[fmpq_mat([[int(H.get(tuple((k,i,j)[axes.index(a)]for a in range(3)),0))for j in range(9)]for i in range(9)])for k in range(9)]
    E=fmpq_mat([[int(i==j==8)for j in range(9)]for i in range(9)])
    def con(f):return sum((a*m for a,m in zip(f,M)),fmpq_mat(9,9))
    N=con(d['f']);assert str(N.det())==d['ref_det']
    assert [d[k][8]for k in ('f','u','v','w')]==[0,0,0,1]
    G=N.inv();A,B,C=[con(d[k])*G for k in ('u','v','w')];F=E*G
    C0=[A*B-B*A,B*C-C*B,C*A-A*C]
    C1=[fmpq_mat(9,9),B*F-F*B,F*A-A*F]
    def at(as0,z):
        W=sum((fmpq(str(k))*A for k,A in zip(z,as0)),fmpq_mat(9,9))
        return fmpq_mat([[W[i,j]for j in d['cols']]for i in d['rows']])
    def pair(z):
        W=at(C0,z);V=at(C1,z);u=(W+V).det();v=(W-V).det()
        return (u-v)/2,(u+v)/2-W.det()
    def f_q(x): return fmpq(str(x))
    Ls=[sp.Poly(s,*X)for s in d['factored']]
    assert len({str(s.monic())for s in Ls})==8
    for s in Ls:assert s.total_degree()==1 and s.TC()==0
    def prod(z):
        u=fmpq(1)
        for A in Ls:u*=f_q(A.eval(dict(zip(X,z))))
        return u
    vals=[((p,q,1),pair((p,q,1))[1],prod((p,q,1)))for p in range(9)for q in range(9-p)]
    z,a,b=next(t for t in vals if t[2]);assert a
    scale=a/b;assert all(a==b*scale for z,a,b in vals)
    seen={0};edges=[]
    for ed in d['edges']:
        i,j=ed['i'],ed['j'];z=list(map(sp.Rational,ed['point']))
        assert Ls[i].eval(dict(zip(X,z)))==Ls[j].eval(dict(zip(X,z)))==0
        assert any(z)and pair(z)[0]==fmpq(ed['F1'])!=0
        edges.append([i,j])
    while 1:
        new=seen|{b for a,b in edges+[[j,i]for i,j in edges]if a in seen}
        if new==seen:break
        seen=new
    assert len(seen)==8
    R.append(dict(axis=h,factor_scale=str(scale),interpolation_points=len(vals),certified_edges=len(edges),connected=True))
 with Path('FMM-A1579-pure-cube-pole-tangent-independent-result.json').open('x')as file:json.dump(R,file,indent=2)
 print(R)
if __name__=='__main__':main()
