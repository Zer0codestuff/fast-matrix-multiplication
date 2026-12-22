"""Rebuild two universal cube-shift certificates with symbolic determinants and Lagrange."""
from pathlib import Path
import math,json
import sympy as sp
from flint import nmod_mat,nmod_poly,fmpq_mat,fmpz_mat,fmpq_poly
from fmm_a1527_exact_completion_coordinates import exact

def mons(d):
 return [(i,j,d-i-j)for i in range(d+1)for j in range(d-i+1)]

def main():
 raw=json.loads(Path('FMM-A1570-pure-L-cube-Macaulay-local-timezero-result.json').read_text())
 assert len(raw['records'])==2
 p=raw['prime']
 assert sp.isprime(p)>0 and p>105
 x,y,z,t=sp.symbols('p q r t')
 H=exact()
 C=[sp.Matrix(9,9,lambda i,j:H.get((k,i,j),0))for k in range(9)]
 L=sp.eye(9)[:,8]
 mon14=mons(14);mon7=mons(7);factors=[];out=[]
 for r in raw['records']:
    def contract(a): return sum((n*v for n,v in zip(a,C)),sp.zeros(9))
    N=contract(r['f'])
    assert N.det()==int(r['det']) and r['f'][8]==0
    M=[(contract(r[key])+r[key][8]*t*(L*L.T))*N.inv() for key in ('u','v','w')]
    K=sum((a*(U*V-V*U) for a,U,V in zip((x,y,z),M,M[1:]+M[:1])),sp.zeros(9))
    K=K.extract(r['minor_rows'],r['minor_cols'])
    D=sp.Poly(K.det(method='domain-ge'),x,y,z,t,domain=sp.QQ)
    assert D.degree_list()[-1]==2 and all(e[-1]>0 and sum(e[:3])==8 for e,_ in D.terms())
    den=math.lcm(*(int(q.q)for q in D.coeffs()))
    d=[{e[:3]:int(den*q) for e,q in D.terms()if e[-1]==s}for s in (1,2)]
    def row(rd,ex,j,m):
        f=tuple(c1-c2 for c1,c2 in zip(m,ex))
        v=tuple(a+int(h==j)for h,a in enumerate(f))
        return 0 if min(f)<0 else rd.get(v,0)*v[j]
    A,B=[[[row(rd,mon7[i%len(mon7)],i//len(mon7),mon14[j])for j in r['mac_cols']]for i in r['mac_rows']]for rd in d]
    # The corank of A proves the vanishing order at t=0. Rank B controls top degree.
    top=fmpq_mat(B).rank();zero=105-fmpq_mat(A).rank()
    assert zero==r['ord_A_bound']
    Ap=nmod_mat(A,p);Bp=nmod_mat(B,p)
    # Different integer-polynomial reconstruction: single falling-product Lagrange.
    U=nmod_poly([1],p);linear=[nmod_poly([-j,1],p)for j in range(106)]
    for E in linear:U*=E
    F=nmod_poly([],p)
    for j,E in enumerate(linear):
        Q,R=divmod(U,E);assert not R
        F+=Q*(int((Ap+Bp*j).det())*pow(int(Q(j)),-1,p))
    assert list(map(int,F.coeffs()))==r['coeffs']
    assert F.degree()==r['degree'] and not F% (nmod_poly([0,1],p)**zero)
    assert all(int(F(j))==int((Ap+Bp*j).det())for j in (187,381,976))
    # Independently recover the characteristic-zero determinant itself.
    Az=fmpz_mat(A);Bz=fmpz_mat(B)
    Fq=fmpq_poly([]);base=fmpq_poly([1])
    for j in range(top+1):
        dj=(Az+j*Bz).det()
        Fq+=base*((dj-Fq(j))/math.factorial(j))
        base*=fmpq_poly([-j,1])
    assert all(c.q==1 for c in Fq.coeffs())
    assert Fq(top+1)==(Az+(top+1)*Bz).det()
    assert [int(c)%p for c in Fq.coeffs()]==r['coeffs']
    assert Fq.degree()==r['degree'] and not Fq%fmpq_poly([0,0,1])
    factors.append(Fq//fmpq_poly([0,0,1]))
    out.append(dict(tr=r['tr'],rank_B=top,degree=Fq.degree(),corank_A=zero,leading_coeff_mod_p=int(F[F.degree()]),coefficient_at_corank_mod_p=int(F[zero]),holdouts=[int(F(j))for j in (187,381,976)],determinant_coefficients=list(map(str,Fq.coeffs()))))
    print(r['tr'],top,Fq.degree(),zero,flush=True)
 g=factors[0].gcd(factors[1]);assert g.degree()==0
 with Path('FMM-A1572-pure-L-cube-independent-replay-result.json').open('x')as file:json.dump(dict(prime=p,records=out,gcd=list(map(int,g.coeffs()))),file,indent=2)
 print('gcd',g,flush=True)
if __name__=='__main__':main()
