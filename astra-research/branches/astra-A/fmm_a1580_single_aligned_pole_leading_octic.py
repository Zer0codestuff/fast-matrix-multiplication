"""Explore the leading octic of a general one-sided boundary pole."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1570_cube_line_macaulay_small_zero_pencil import mac
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(7417911)
 X=sp.symbols('p q r');L=sp.eye(9)[:,8];out=[]
 raw=json.loads(Path('FMM-A1578-pure-cube-pole-tangent-certificate-result.json').read_text())
 for d in raw:
    h=d['h'];axes=[h,(h+1)%3,(h+2)%3]
    M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[axes.index(a)]for a in range(3)),0))for k in range(9)]
    def mat(f):return sum((z*m for z,m in zip(f,M)),sp.zeros(9))
    N=mat(d['f']);G=N.inv();A,B,C=[mat(d[k])*G for k in ('u','v','w')]
    K=sum((k*V for k,V in zip(X,[A*B-B*A,B*C-C*B,C*A-A*C])),sp.zeros(9)).extract(d['rows'],d['cols'])
    k0=K.det(method='domain-ge')
    for j in range(8):
        v=sp.Matrix([rr.randint(-2,2)for _ in range(9)])
        for rev in (0,1):
            E=(v*L.T if rev==0 else L*v.T)*G
            J=(X[1]*(B*E-E*B)+X[2]*(E*A-A*E)).extract(d['rows'],d['cols'])
            p1=(K+J).det(method='domain-ge');p2=(K-J).det(method='domain-ge')
            F2=sp.Poly((p1+p2-2*k0)/2,*X,domain=sp.QQ)
            if not F2:print(h,j,rev,'zero',flush=True);continue
            f=F2.clear_denoms()[1].primitive()[1]
            factors=sp.factor_list(f.as_expr(),*X)[1]
            deg=[sp.Poly(z,*X).total_degree() for z,e in factors for _ in range(e)]
            H1=mac(f);r0=nmod_mat([[z%1009 for z in row]for row in H1],1009).rank()
            out.append(dict(h=h,j=j,rev=rev,v=list(map(int,v)),degrees=deg,rank=r0,factors=[[str(z),e]for z,e in factors]))
            print(h,j,rev,deg,r0,flush=True)
 with Path('FMM-A1580-single-aligned-pole-leading-octic-result.json').open('x')as file:json.dump(out,file,indent=2)
if __name__=='__main__':main()
