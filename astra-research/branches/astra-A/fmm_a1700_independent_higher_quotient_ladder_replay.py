"""Reconstruct every residual geometry and independently replay all higher quotient certificates."""
from pathlib import Path
import itertools as it,json,random,collections as co
import sympy as sp
from flint import fmpq as Q,fmpq_mat as Mat,fmpq_poly
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1634_exact_double_L_two_pivot_transport import ri
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def read(A):return Mat([[Q(v)for v in r]for r in A])
def can(A):
 M,c=A.rref();return M[:len(c),:]
def null(A):return sp.Matrix.hstack(*A.nullspace()).T if A.nullspace()else sp.zeros(0,A.cols)
def cv(A):return Mat([[Q(str(x))for x in r]for r in A.tolist()])
def cut(A,I,J):return Mat([[A[i,j]for j in J]for i in I])
def at(f,M):return sum((a*m for a,m in zip(f,M)),Mat(9,9))
def extq(M):
 return [Mat([sum((a.tolist()[i]for a in M),[])for i in range(9)]).rank(),Mat(sum((m.tolist()for m in M),[])).rank()]
def comm(M,f,u,v,rs,cs):
 F,A,B=[cut(at(t,M),rs,cs)for t in (f,u,v)]
 assert F.det()
 G=F.transpose().solve(A.transpose()).transpose()
 H=F.transpose().solve(B.transpose()).transpose()
 return (G*H-H*G).rank(),F.det()
def verify_param(d,M,threshold):
 h=d['h']
 A0=at([Q(u[0])for u in d['reference_direction']],M)
 A1=at([Q(u[0])for u in d['varying_direction']],M)
 F=[at(list(map(Q,u)),M)for u in zip(*d['fixed'])]
 def tensor(t):return [A0+t*A1,*F]if t is not None else [A1,*F]
 def flat(T,j):
    if j:T=[M.transpose()for M in T]
    return Mat([sum((a.tolist()[i]for a in T),[])for i in range(9)])
 g=None
 for C in d['charts']:
    p=fmpq_poly(list(map(Q,C['poly'])));assert p
    degree=sum(i<9 for i in C['cols']);assert p.degree()<=degree
    for t in range(-3,degree-2):
       assert p(Q(t))==cut(flat(tensor(Q(t)),C['side']),C['rows'],C['cols']).det()
    g=p if g is None else g.gcd(p)
 assert g and list(map(str,g.coeffs()))==d['gcd']
 infinity=d['infinity']
 if infinity:assert cut(flat(tensor(None),infinity['side']),infinity['rows'],infinity['cols']).det()==Q(infinity['det'])!=0
 x=sp.symbols('x');q=sp.Poly(sum(sp.Rational(str(a))*x**i for i,a in enumerate(g.coeffs())),x)
 fs=q.factor_list()[1];assert all(p0.degree()==1 for p0,e in fs)
 roots=[Q(str(-p0.nth(0)/p0.nth(1)))for p0,e in fs]
 if not infinity:roots.append(None)
 checks=[]
 for t in roots:
    A=tensor(t);f=extq(A);a0=dict(t=str(t),flatten=f)
    if max(f)<threshold:
       rr=random.Random(63154380+h);hit=None
       for _ in range(200):
          u,v,w=[[rr.randint(-2,2)for _ in range(len(A))]for _ in range(3)]
          N=at(u,A);C=ri(N)
          if len(C)>=threshold:
             hit=dict(f=u,rank=len(C));break
          if not C:continue
          B=ri(cut(N,range(9),C).transpose())
          r,d0=comm(A,u,v,w,B,C)
          if r>2*(threshold-1-len(C)):
             hit=dict(f=u,u=v,v=w,rows=B,cols=C,det=str(d0),rank=r);break
       assert hit is not None
       a0['hit']=hit
    checks.append(a0)
 return dict(charts=len(d['charts']),gcd=[str(x)for x in g.coeffs()],infinity=bool(infinity),endpoint_checks=checks)
def main():
 H=exact();del H[(9,9,9)]
 flags=json.loads(Path('FMM-A1540-all-three-fixed-L-quotients-rank13-result.json').read_text())
 D4=json.loads(Path('FMM-A1694-three-plane-same-axis-rank7-cover-reduction.json').read_text())
 S4=json.loads(Path('FMM-A1695-same-axis-four-line-exceptional-rank7-pilot.json').read_text())
 P4=json.loads(Path('FMM-A1697-same-axis-four-line-parametric-flattenings.json').read_text())
 P5=json.loads(Path('FMM-A1699-same-axis-five-line-parametric-flattenings.json').read_text())
 S56=json.loads(Path('FMM-A1698-higher-same-axis-rank6-rank4-char-checks.json').read_text())
 R=[]
 for h in range(3):
    ax=[h,(h+1)%3,(h+2)%3]
    M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((idx,i,j)[ax.index(a)]for a in range(3)),0))for idx in range(9)]
    assert sp.Matrix.vstack(*(sp.Matrix(m).reshape(1,81)for m in M)).rank()==9
    M=M[:8];J=flags[h];N=sum((a*m for a,m in zip(J['source']['reference'],M)),sp.zeros(9));B=sp.Matrix(J['flags_basis']).applyfunc(sp.Rational)
    Z=[B.inv()*M*N.inv()*B for M in M];sup={(i,j)for i,j in it.product(range(9),repeat=2)if i!=j and any(M[i,j]for M in Z)}
    assert all((i,l)in sup for i,j in sup for k,l in sup if j==k);assert all((j,i)not in sup for i,j in sup)
    chars=[sp.Matrix([[a[i,i]for a in Z]])for i in range(9)]
    for s,threshold,nchar in [(3,8,2),(4,6,4),(5,4,6)]:
       S4h=S4[h]['cases'];C0=S4h if s==3 else S56[2*h+(s-4)]['cases']
       finite=set();families={};L=0
       for I in it.combinations(range(9),3 if s==3 else nchar):
          X=can(sp.Matrix.vstack(*(chars[i]for i in I)))
          if X.rows==s:finite.add(tuple(X))
          elif s==4 and X.rows==3:families[tuple(X)]=X
          else:assert X.rows>s
       if s==3:
          for I in it.combinations(range(9),2):
             X=can(sp.Matrix.vstack(*(chars[i]for i in I)));assert X.rows==2
             families[tuple(X)]=X
       props=[]
       for X in families.values():
          W=sp.Matrix.hstack(*X.nullspace())
          I=tuple(i for i,v in enumerate(chars)if X.col_join(v).rank()==X.rows)
          assert len(I)==nchar
          P={(i,j)for i,j in sup if i not in I and j not in I}
          E=[]
          for i,j in P:
            if any((i,k)in P and (k,j)in P for k in range(9)):continue
            R0=can(sp.Matrix.vstack(chars[i],chars[j],sp.Matrix([[M[i,j]for M in Z]]))*W)
            if R0.rows==3:E.append(R0)
          Y=null(sp.Matrix.vstack(*(null(T)for T in E)))if E else sp.eye(W.cols)
          if Y.rows==1:
             V=W.T.gauss_jordan_solve(Y.T,freevar=True,)[0]
             V=V.subs({v:0 for v in V.free_symbols})
             finite.add(tuple(can(X.col_join(V.T))))
          elif Y.rows:
             assert Y.rows==2
             props.append((I,W,Y))
       physical={tuple(sp.Matrix(J['plane']).applyfunc(sp.Rational)):J for J in C0}
       assert finite<=set(physical)
       # All finite cases, including cross-checks of sampled family points.
       checks=co.Counter()
       for W,F in physical.items():
          A=sp.Matrix(F['plane']).applyfunc(sp.Rational)
          Q0=sp.Matrix(F['quotient']).applyfunc(sp.Rational)
          assert Q0.rank()==8-s and not any(A*Q0.T)
          V=[at([Q(str(z))for z in u],[cv(m)for m in M])for u in Q0.tolist()]
          if 'flatten'in F:assert extq(V)==F['flatten'] and max(F['flatten'])>=threshold;checks['flat']+=1
          elif F.get('comm'):
             J0=F['comm'];P,Q0=[read(J0[k])for k in ('P','Q')]
             N0,A,B=[P*at(J0[x],V)*Q0 for x in ('f','u','v')]
             assert N0.det()==Q(J0['det'])
             G=N0.inv();K=A*G*B-B*G*A
             assert K.rank()==J0['rank']>2*(threshold-1-J0['order']);checks['comm']+=1
          elif max(F['dims'])>=threshold:
             assert extq(V)==F['dims'];checks['flat']+=1
          else:
             J0=F['hit']
             if 'u' not in J0:assert at(J0['f'],V).rank()>=threshold
             else:
                r,d=comm(V,J0['f'],J0['u'],J0['v'],J0['rs'],J0['cs'])
                assert r==J0['rank'] and d==Q(J0['det']) and r>2*(threshold-1-J0['n'])
             checks['comm']+=1
       param=[]
       if props:
          assert len(props)==1 and s in (3,4)
          I,W,Y=props[0]
          d=P4[h]if s==3 else P5[h]
          assert list(I)==d.get('chars',d.get('char'))
          L=sp.Matrix(d['fixed']).applyfunc(sp.Rational)
          u=sp.Matrix(d['reference_direction']).applyfunc(sp.Rational);v=sp.Matrix(d['varying_direction']).applyfunc(sp.Rational)
          B0=sp.Matrix.hstack(u,v,L)
          assert B0.rank()==9-s and not any(sp.Matrix.vstack(*(chars[i]for i in I))*B0)
          # On ker(already killed characters), Y and physical Y0 represent the same residual restrictions.
          assert (Y*W.gauss_jordan_solve(L)[0]).is_zero_matrix
          yz=Y*W.gauss_jordan_solve(sp.Matrix.hstack(u,v))[0];assert yz.rank()==2
          param.append(verify_param(d,[cv(m)for m in M],threshold))
       print(h,s,'finite',len(finite),'total',len(physical),'checks',dict(checks),'param',param,flush=True)
       R.append(dict(h=h,Wdim=s,lower=threshold,finite=len(finite),total=len(physical),checks=dict(checks),param=param))
 with Path('FMM-A1700-independent-higher-quotient-ladder-replay.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
