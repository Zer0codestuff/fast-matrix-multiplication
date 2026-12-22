import json,itertools as it,math
from pathlib import Path
import sympy as sp
from flint import fmpq_mat,fmpq,nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1586_pole_line_fixed_intersection_certificate import deriv
pts=[(i,j,1)for i in range(9)for j in range(9-i)]
def prod(xs):return math.prod(xs)
def modmat(a):return fmpq_mat(a)
def main():
 H=exact();del H[(9,9,9)]
 records=json.loads(Path('FMM-A1595-infinite-pole-variable-first-octic-result.json').read_text())
 D=json.loads(Path('FMM-A1584-pole-leading-local-exceptional-line-result.json').read_text())
 X=sp.symbols('p q r');R=[]
 mons=[(i,j,8-i-j)for i in range(9)for j in range(9-i)]
 E0=fmpq_mat([[prod(x**k for x,k in zip(z,t))for t in mons]for z in pts])
 E0=E0.inv()
 for rec in records:
   t=rec['axis'];other=(t+1)%3;aligned=(t+2)%3;h=t;axes=[h,(h+1)%3,(h+2)%3]
   for d in [next(a for a in rec['records']if sorted(a['deg'])==[1,7])]:
    M=[modmat([[int(H.get(tuple((a,i,j)[axes.index(z)]for z in range(3)),0))for j in range(9)]for i in range(9)])for a in range(9)]
    def con(f):return sum(((a)*m for a,m in zip(f,M)),fmpq_mat(9,9))
    G=con(d['f']).inv();A,B,C=[con(d[key])*G for key in ('u','v','w')]
    E=fmpq_mat([[int(i==j==8)for j in range(9)]for i in range(9)])*G
    C0=[A*B-B*A,B*C-C*B,C*A-A*C]
    C1=[fmpq_mat(9,9),B*E-E*B,E*A-A*E]
    DE=[]
    for j in range(9):
        M0=fmpq_mat([[int(i==j and k==8)for k in range(9)]for i in range(9)])*G
        sf,su,sv,sw=[d[key][8] for key in ('f','u','v','w')]
        J0=M0*sf
        dA,dB,dC=[M0*k-X0*J0 for X0,k in zip((A,B,C),(su,sv,sw))]
        dE=-(E*J0)
        DE.append(([dA*B+A*dB-dB*A-B*dA,dB*C+B*dC-dC*B-C*dB,dC*A+C*dA-dA*C-A*dC],
                   [fmpq_mat(9,9),dB*E+B*dE-dE*B-E*dB,dE*A+E*dA-dA*E-A*dE]))
    def at(as0,z):
        W=sum((k*A for k,A in zip(z,as0)),fmpq_mat(9,9))
        return fmpq_mat([[W[i,j]for j in d['cols']]for i in d['rows']])
    O=[]
    for z in pts:
        U=at(C0,z);V=at(C1,z);Ou=U+V;Od=U-V
        f1=(Ou.det()-Od.det())/2
        assert (Ou.det()+Od.det())/2==U.det()
        v2=[(deriv(Ou,at(Q,z)+at(S0,z))+deriv(Od,at(Q,z)-at(S0,z)))/2-deriv(U,at(Q,z))for Q,S0 in DE]
        O.append(v2+[f1])
    W=fmpq_mat(O);sh=fmpq_mat([r[:9]for r in O])
    assert sh.rank()==0 and W.rank()==1
    Q=E0*W
    F=sp.Poly(sum(sp.Rational(str(Q[i,9]))*sp.prod(x**k for x,k in zip(X,e))for i,e in enumerate(mons)),*X,domain=sp.QQ)
    factors=sp.factor_list(F.as_expr(),*X)[1]
    assert len(factors)==2 and all(e==1 for t,e in factors)
    ls=[sp.Poly(q,*X)for q,_ in factors]
    assert sorted(q.total_degree()for q in ls)==[1,7]
    h7=next(q for q in ls if q.total_degree()==7).clear_denoms()[1].primitive()[1]
    def mons0(d):return [(i,j,d-i-j)for i in range(d+1)for j in range(d-i+1)]
    dec=[[a,b] for a,b in h7.terms()]
    W=[]
    for h in range(3):
      J=h7.diff(X[h]);d0=dict(J.terms())
      for e in mons0(6):
        W.append([int(d0.get(tuple(a-b for a,b in zip(u,e)),0))for u in mons0(12)])
    ranks=[nmod_mat([[z%p for z in r]for r in W],p).rank()for p in (101,1009)]
    assert min(ranks)>=80
    print(t,ranks,'zero nuisance and quadratic',flush=True)
    R.append(dict(axis=t,rank_checks=ranks,quadratic_zero=True,nuisance_zero=True,linear_factor=str(next(q.as_expr()for q in ls if q.total_degree()==1)),septic=str(h7.as_expr()),data=d))
 with Path('FMM-A1597-infinite-pole-double-zero-branch-certificate-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
