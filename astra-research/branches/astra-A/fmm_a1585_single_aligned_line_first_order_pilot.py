"""Preserve the regular transverse nuisance in the complete first-order pole equation."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
P=1009
pts=[(i,j,1)for i in range(9)for j in range(9-i)]
qmons=[(i,j,4-i-j)for i in range(5)for j in range(5-i)]
def mod(x):
 a,b=sp.fraction(x)
 return int(a)*pow(int(b),-1,P)%P
def modmat(a):return nmod_mat([[x%P for x in r]for r in a],P)
def prod(xs):
 a=1
 for x in xs:a=(a*x)%P
 return a
def deriv(A,D):
 a=A.det()
 if a:
    Q=A.inv()*D
    return a*sum(Q[i,i]for i in range(A.nrows()))
 W=A.tolist();R=D.tolist()
 return sum(nmod_mat([[int(z)if j!=k else int(R[i][j])for j,z in enumerate(r)]for i,r in enumerate(W)],P).det()for k in range(A.ncols()))
def main():
 H=exact();del H[(9,9,9)]
 records=json.loads(Path('FMM-A1578-pure-cube-pole-tangent-certificate-result.json').read_text())
 lines=json.loads(Path('FMM-A1584-pole-leading-local-exceptional-line-result.json').read_text())
 X=sp.symbols('p q r');lam=sp.symbols('z');R={}
 e0=lambda i:[int(j==i)for j in range(9)]
 L=e0(8)
 for target,S in lines.items():
   t=int(target);other=(t+1)%3;aligned=(t+2)%3
   R[t]={}
   for k in (0,1,-1,2,-2,7):
      checks=[]
      for d0 in S:
        d=records[d0['held']];h=d['h'];axes=[h,(h+1)%3,(h+2)%3]
        M=[modmat([[int(H.get(tuple((a,i,j)[axes.index(z)]for z in range(3)),0))for j in range(9)]for i in range(9)])for a in range(9)]
        def con(f):return sum(((a%P)*m for a,m in zip(f,M)),nmod_mat(9,9,P))
        G=con(d['f']).inv();A,B,C=[con(d[key])*G for key in ('u','v','w')]
        hv=[L[:],L[:],L[:]];hv[t]=[u+k*v for u,v in zip(L,d0['base_direction'])]
        def outer(a,b):return modmat([[i*j for j in b]for i in a])
        E=outer(hv[axes[1]],hv[axes[2]])*G
        C0=[A*B-B*A,B*C-C*B,C*A-A*C]
        C1=[nmod_mat(9,9,P),B*E-E*B,E*A-A*E]
        DE=[]
        for j in range(9):
            V=[L[:],L[:],L[:]];V[other]=e0(j)
            M0=outer(V[axes[1]],V[axes[2]])*G
            sf,su,sv,sw=[sum(x*y for x,y in zip(d[key],V[h]))%P for key in ('f','u','v','w')]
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
        W=nmod_mat(O,P)
        factors=[(sp.Poly(sp.sympify(B['poly']).subs(lam,k),*X),B['base_factors'])for B in d0['factors']]
        # For k=0 the endpoint factors may split further, but we retain only the limiting partitions of the line.
        cert=[];rankhist=co.Counter()
        for I in d0['balanced_cut_lists']:
          J0,J1=sp.Integer(1),sp.Integer(1)
          for A,L0 in factors:
            if L0[0]in I:J0*=A.as_expr()
            else:J1*=A.as_expr()
          J0=sp.Poly(J0,*X);J1=sp.Poly(J1,*X)
          B0=[]
          for z in pts:
            a=mod(J0.eval(dict(zip(X,z))));b=mod(J1.eval(dict(zip(X,z))))
            m=[prod(pow(k,t,P)for k,t in zip(z,idx))for idx in qmons]
            B0.append([a*x%P for x in m]+[b*x%P for x in m])
          K,n=nmod_mat(B0,P).transpose().nullspace();Y=nmod_mat([[int(K[j,i])for j in range(45)]for i in range(n)],P)*W
          assert n>=16
          rows=[[int(z)for z in row]for row in Y.tolist()]
          r=nmod_mat([r[:9]for r in rows],P).rank();r1=Y.rank()
          rankhist[(r,r1)]+=1
          cert.append(dict(cut=I,rank=r,augmented=r1,rows=rows))
        print(t,k,h,dict(rankhist),flush=True);checks.append(cert)
      hist=co.Counter();good=[]
      for c,d in it.product(*checks):
         W=c['rows']+d['rows']
         r=nmod_mat([x[:9]for x in W],P).rank();r1=nmod_mat(W,P).rank()
         hist[r,r1]+=1
         if r==r1:good.append([c['cut'],d['cut'],r])
      print('combo',t,k,dict(hist),'consistent mod',len(good),flush=True)
      R[t][k]=dict(hist=[[list(a),b]for a,b in hist.items()],consistent=good,checks=checks)
 with Path('FMM-A1585-single-aligned-line-first-order-pilot-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
