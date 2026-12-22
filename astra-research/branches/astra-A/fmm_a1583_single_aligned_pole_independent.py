"""Independent exact evaluation and rank verification for three one-aligned leading octics."""
import json,itertools as it,math
from pathlib import Path
import sympy as sp
from flint import fmpq_mat,fmpq,nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
def main():
 H=exact();del H[(9,9,9)]
 records=json.loads(Path('FMM-A1578-pure-cube-pole-tangent-certificate-result.json').read_text())
 pilot=json.loads(Path('FMM-A1580-single-aligned-pole-leading-octic-result.json').read_text())
 X=sp.symbols('p q r');R=[]
 for d in records:
    h=d['h'];axes=[h,(h+1)%3,(h+2)%3]
    b=next(z for z in pilot if z['h']==h and z['rev']==0 and z['rank']>=105)
    M=[fmpq_mat([[int(H.get(tuple((k,i,j)[axes.index(a)]for a in range(3)),0))for j in range(9)]for i in range(9)])for k in range(9)]
    E=fmpq_mat([[b['v'][i]*int(j==8)for j in range(9)]for i in range(9)])
    def con(f):return sum((a*m for a,m in zip(f,M)),fmpq_mat(9,9))
    G=con(d['f']).inv();A,B,C=[con(d[k])*G for k in ('u','v','w')];F=E*G
    C0=[A*B-B*A,B*C-C*B,C*A-A*C]
    C1=[fmpq_mat(9,9),B*F-F*B,F*A-A*F]
    def at(as0,z):
        W=sum((k*A for k,A in zip(z,as0)),fmpq_mat(9,9))
        return fmpq_mat([[W[i,j]for j in d['cols']]for i in d['rows']])
    def eval2(z):
        W=at(C0,z);V=at(C1,z)
        return ((W+V).det()+(W-V).det())/2-W.det()
    pol=sp.Poly(sp.prod(sp.sympify(s)**p for s,p in b['factors']),*X)
    assert pol.is_homogeneous and pol.total_degree()==8
    vals=[((p,q,1),eval2((p,q,1)),fmpq(str(pol.eval({X[0]:p,X[1]:q,X[2]:1}))))for p in range(9)for q in range(9-p)]
    z,a,c=next(t for t in vals if t[2]);assert a
    scale=a/c;assert all(a==c*scale for z,a,c in vals)
    def mons(d):return [(i,j,d-i-j)for i in range(d+1)for j in range(d-i+1)]
    mon14=mons(14);rows=[]
    for x in X:
      Q=pol.diff(x)
      for e in mons(7):
         rows.append([int(Q.coeff_monomial(tuple(a-b for a,b in zip(m,e))))if all(a>=b for a,b in zip(m,e))else 0 for m in mon14])
    P=101;rank=nmod_mat([[x%P for x in L]for L in rows],P).rank()
    assert rank>=105
    R.append(dict(axis=h,vector=b['v'],trial=b['j'],scale=str(scale),points=len(vals),prime=P,rank=rank))
 with Path('FMM-A1583-single-aligned-pole-independent-result.json').open('x')as file:json.dump(R,file,indent=2)
 print(R)
if __name__=='__main__':main()
