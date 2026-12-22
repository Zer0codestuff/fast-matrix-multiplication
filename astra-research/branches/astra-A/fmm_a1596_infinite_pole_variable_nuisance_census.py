"""Rank of the exact-order regular nuisance in 8-minors at the exceptional pole at infinity."""
import json,collections as co
import sympy as sp
from pathlib import Path
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1585_single_aligned_line_first_order_pilot import prod,deriv,P,pts,modmat
def main():
 H=exact();del H[(9,9,9)]
 records=json.loads(Path('FMM-A1595-infinite-pole-variable-first-octic-result.json').read_text())
 D=json.loads(Path('FMM-A1584-pole-leading-local-exceptional-line-result.json').read_text())
 X=sp.symbols('p q r');R=[]
 mons=[(i,j,8-i-j)for i in range(9)for j in range(9-i)]
 E0=nmod_mat([[prod(pow(x,k,P)for x,k in zip(z,t))for t in mons]for z in pts],P)
 E0=E0.inv()
 for rec in records:
   t=rec['axis'];other=(t+1)%3;aligned=(t+2)%3;h=t;axes=[h,(h+1)%3,(h+2)%3]
   for d in rec['records']:
    M=[modmat([[int(H.get(tuple((a,i,j)[axes.index(z)]for z in range(3)),0))for j in range(9)]for i in range(9)])for a in range(9)]
    def con(f):return sum(((a%P)*m for a,m in zip(f,M)),nmod_mat(9,9,P))
    G=con(d['f']).inv();A,B,C=[con(d[key])*G for key in ('u','v','w')]
    E=nmod_mat([[int(i==j==8)for j in range(9)]for i in range(9)],P)*G
    C0=[A*B-B*A,B*C-C*B,C*A-A*C]
    C1=[nmod_mat(9,9,P),B*E-E*B,E*A-A*E]
    DE=[]
    for j in range(9):
        M0=nmod_mat([[int(i==j and k==8)for k in range(9)]for i in range(9)],P)*G
        sf,su,sv,sw=[d[key][8]%P for key in ('f','u','v','w')]
        J0=M0*sf
        dA,dB,dC=[M0*k-X0*J0 for X0,k in zip((A,B,C),(su,sv,sw))]
        dE=-(E*J0)
        DE.append(([dA*B+A*dB-dB*A-B*dA,dB*C+B*dC-dC*B-C*dB,dC*A+C*dA-dA*C-A*dC],
                   [nmod_mat(9,9,P),dB*E+B*dE-dE*B-E*dB,dE*A+E*dA-dA*E-A*dE]))
    def at(as0,z):
        W=sum((k*A for k,A in zip(z,as0)),nmod_mat(9,9,P))
        return nmod_mat([[int(W[i,j])for j in d['cols']]for i in d['rows']],P)
    O=[]
    for z in pts:
        U=at(C0,z);V=at(C1,z);Ou=U+V;Od=U-V
        f1=int((Ou.det()-Od.det())/2)
        v2=[int((deriv(Ou,at(Q,z)+at(S0,z))+deriv(Od,at(Q,z)-at(S0,z)))/2-deriv(U,at(Q,z)))for Q,S0 in DE]
        O.append(v2+[f1])
    W=nmod_mat(O,P);sh=nmod_mat([r[:9]for r in O],P)
    Q=E0*W
    J=[sp.Poly(sum(int(Q[i,j])*sp.prod(x**k for x,k in zip(X,e))for i,e in enumerate(mons)),*X,modulus=P)for j in range(10)]
    g=J[-1]
    for f in J[:-1]:g=g.gcd(f)
    print(t,sh.rank(),W.rank(),g.total_degree(),str(g.as_expr())[:180],flush=True)
    R.append(dict(axis=t,rank=sh.rank(),augmented=W.rank(),gcd_degree=g.total_degree(),gcd=str(g.as_expr()),data=d,coeffs=[[int(z)for z in r]for r in Q.tolist()]))
 with Path('FMM-A1596-infinite-pole-variable-nuisance-census-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
