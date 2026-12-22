"""One moving slice kills all constant/regular nuisance at the infinity direction."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from flint import fmpq_mat,fmpq,nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
def main():
 H=exact();del H[(9,9,9)]
 records=json.loads(Path('FMM-A1602-infinite-pole-single-varying-slice-api-result.json').read_text())
 D=json.loads(Path('FMM-A1584-pole-leading-local-exceptional-line-result.json').read_text())
 X=sp.symbols('p q r');R=[]
 def mons(d):return [(i,j,d-i-j)for i in range(d+1)for j in range(d-i+1)]
 for rec in records:
    h=rec['axis'];ax=[h,(h+1)%3,(h+2)%3]
    d=next(A for A in rec['records']if sorted(A['deg'])==[1,1,1,5])
    dt=D[str(h)][0]['base_direction']
    M=[fmpq_mat([[int(H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for j in range(9)]for i in range(9)])for k in range(9)]
    assert [sum(a*b for a,b in zip(d[k],dt))for k in ('f','u','v','w')]==[0,0,0,1]
    assert [d[k][8]for k in ('f','u','v','w')]==[0,0,0,1]
    L=[int(i==8)for i in range(9)]
    def outer(c):return fmpq_mat([[x*y for y in L]for x in c])
    def con(f):return sum((a*m for a,m in zip(f,M)),fmpq_mat(9,9))
    N=con(d['f']);G=N.inv();A,B,C=[con(d[k])*G for k in ('u','v','w')]
    E=outer(L)*G
    def sub(A):return fmpq_mat([[A[i,j]for j in d['cols']]for i in d['rows']])
    def base(z):
        p,q,r=z
        return sub(p*(A*B-B*A)+q*(B*C-C*B)+r*(C*A-A*C))
    def change(z,U):
        _,q,r=z
        return sub(q*(B*U-U*B)+r*(U*A-A*U))
    q1=sp.Poly(d['poly'],*X)
    assert q1.is_homogeneous and q1.total_degree()==8
    rr=[]
    for p0 in range(9):
      for q0 in range(9-p0):
        z=[p0,q0,1];K=base(z);J=change(z,E);S=(K+J).det();T=(K-J).det()
        assert (S+T)/2==K.det()
        F1=(S-T)/2
        assert F1==fmpq(str(q1.eval(dict(zip(X,z)))))
        for j in range(9):
           v=[int(i==j)for i in range(9)];K1=K+change(z,outer(v)*G)
           assert ((K1+J).det()-(K1-J).det())/2==F1
        rr.append(z)
    fs=sp.factor_list(q1.as_expr(),*X)[1];assert len(fs)==4 and all(e==1 for p,e in fs)
    A0=[sp.Poly(p,*X)for p,e in fs];assert sorted(p.total_degree()for p in A0)==[1,1,1,5]
    F5=next(z for z in A0 if z.total_degree()==5)
    F5=F5.clear_denoms()[1].primitive()[1]
    x,y,z=X
    F0=sp.Poly(F5.as_expr(),x);assert F0.degree()==2
    g=sp.Poly(sp.gcd_list([v.subs(z,1)for v in F0.all_coeffs()]),y,domain=sp.QQ)
    assert g.degree()==0 and F0.LC().subs(z,0)!=0
    dis=sp.Poly(sp.discriminant(F0.as_expr().subs(z,1),x),y,domain=sp.QQ)
    assert dis.degree()==8 and dis.gcd(dis.diff()).degree()==0
    print(h,N.det(),dis.degree(),'discriminant squarefree',flush=True)
    R.append(dict(axis=h,coefficient_gcd=str(g.as_expr()),squarefree_discriminant=str(dis.as_expr()),perturbation_tests=9*len(rr),points=len(rr),data=d,
                   quintic=str(F5.as_expr()),linear_forms=[str(s.as_expr())for s in A0 if s.total_degree()==1]))
 with Path('FMM-A1604-exceptional-infinity-all-delta-proof-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
