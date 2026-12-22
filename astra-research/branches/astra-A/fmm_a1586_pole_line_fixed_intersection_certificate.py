"""Exact first-order pole equations at intersections of the persistently fixed factors."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from flint import fmpq_mat,fmpq
from fmm_a1527_exact_completion_coordinates import exact
def deriv(A,D):
 a=A.det()
 if a:
    Q=A.inv()*D
    return a*sum(Q[i,i]for i in range(A.nrows()))
 W=A.tolist();R=D.tolist()
 return sum(fmpq_mat([[z if j!=k else R[i][j]for j,z in enumerate(r)]for i,r in enumerate(W)]).det()for k in range(A.ncols()))
def main():
 H=exact();del H[(9,9,9)]
 records=json.loads(Path('FMM-A1578-pure-cube-pole-tangent-certificate-result.json').read_text())
 lines=json.loads(Path('FMM-A1584-pole-leading-local-exceptional-line-result.json').read_text())
 X=sp.symbols('p q r');lam=sp.symbols('z');R={}
 e0=lambda i:[int(j==i)for j in range(9)]
 L=e0(8)
 def fq(a):return fmpq(str(a))
 for target,S in lines.items():
   t=int(target);other=(t+1)%3;aligned=(t+2)%3;R[t]=[]
   for d0 in S:
        d=records[d0['held']];h=d['h'];axes=[h,(h+1)%3,(h+2)%3]
        M=[fmpq_mat([[int(H.get(tuple((a,i,j)[axes.index(z)]for z in range(3)),0))for j in range(9)]for i in range(9)])for a in range(9)]
        def con(f):return sum((a*m for a,m in zip(f,M)),fmpq_mat(9,9))
        G=con(d['f']).inv();A,B,C=[con(d[key])*G for key in ('u','v','w')]
        C0=[A*B-B*A,B*C-C*B,C*A-A*C]
        def outer(a,b):return fmpq_mat([[i*j for j in b]for i in a])
        def at(as0,z):
            W=sum((k*A for k,A in zip(z,as0)),fmpq_mat(9,9))
            return fmpq_mat([[W[i,j]for j in d['cols']]for i in d['rows']])
        fs=[B['poly'] for B in d0['factors']if B['deg']==1]
        assert all(not sp.sympify(B).has(lam) for B in fs)
        Ls=[sp.Matrix([sp.sympify(B).coeff(q)for q in X])for B in fs]
        Z=[([fq(z)for z in Ls[i].cross(Ls[j])],i,j)for i,j in it.combinations(range(len(Ls)),2)]
        answers={}
        for k in (0,1,-1):
            hv=[L[:],L[:],L[:]];hv[t]=[u+k*v for u,v in zip(L,d0['base_direction'])]
            E=outer(hv[axes[1]],hv[axes[2]])*G
            C1=[fmpq_mat(9,9),B*E-E*B,E*A-A*E]
            DE=[]
            for j in range(9):
                V=[L[:],L[:],L[:]];V[other]=e0(j)
                M0=outer(V[axes[1]],V[axes[2]])*G
                sf,su,sv,sw=[sum(x*y for x,y in zip(d[key],V[h]))for key in ('f','u','v','w')]
                J0=M0*sf
                dA,dB,dC=[M0*k-X0*J0 for X0,k in zip((A,B,C),(su,sv,sw))]
                dE=-(E*J0)
                DE.append(([dA*B+A*dB-dB*A-B*dA,dB*C+B*dC-dC*B-C*dB,dC*A+C*dA-dA*C-A*dC],
                           [fmpq_mat(9,9),dB*E+B*dE-dE*B-E*dB,dE*A+E*dA-dA*E-A*dE]))
            for z,i,j in Z:
                U=at(C0,z);V=at(C1,z);Ou=U+V;Od=U-V
                f1=(Ou.det()-Od.det())/2
                dv=[(deriv(Ou,at(Q,z)+at(S0,z))+deriv(Od,at(Q,z)-at(S0,z)))/2-deriv(U,at(Q,z))for Q,S0 in DE]
                answers.setdefault((i,j),[]).append((f1,dv))
        result=[]
        for (i,j),V in answers.items():
            f1=[V[0][0],(V[1][0]-V[2][0])/2]
            assert V[1][0]+V[2][0]==2*V[0][0]
            if any(any(D)for _,D in V)or not any(f1):continue
            result.append(dict(edge=[i,j],coeffs=list(map(str,f1))))
        print(t,h,'edges',result,flush=True)
        R[t].append(dict(axis=h,factors=fs,edges=result))
 with Path('FMM-A1586-pole-line-fixed-intersection-certificate-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
