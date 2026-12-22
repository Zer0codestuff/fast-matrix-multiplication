"""Parameterized forced spectral slots and residual rank-six minor tests."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import rankf
z=sp.Symbol('t')
def matrices(X,d,h):
 a,b=(h+1)%3,(h+2)%3;M=[sp.zeros(d[a],d[b])for _ in range(d[h])]
 for q,v in X.items():M[q[h]][q[a],q[b]]=v
 return M
def const_norm(M,L):
 N=sp.Matrix.hstack(*L.T.nullspace());D=[sum((N[i,j]*M[i]for i in range(len(M))),sp.zeros(M[0].rows))for j in range(N.cols)]
 for i in range(1,12):
    W=sp.Matrix([i**k for k in range(len(D))]);C=sum((W[k]*U for k,U in enumerate(D)),sp.zeros(M[0].rows))
    if C.det():return C,N*W
def eigen(B,Y):
 W=[B.gauss_jordan_solve(A*B)[0]for A in Y]
 for i in range(1,10):
    H=sum((i**k*A for k,A in enumerate(W)),sp.zeros(B.cols))
    V=H.eigenvects()
    if any(len(z)!=1 for e,m,z in V)or len(V)!=B.cols:continue
    for _,_,vs in V:
        c=B*vs[0];j=next(j for j,v in enumerate(c)if v)
        r=tuple((A*c)[j]/c[j]for A in Y)
        assert all(A*c==f*c for A,f in zip(Y,r))
        yield r,c
    break
def run(S,L):
 X=tensor(S);I=marginal_pivots(X);Z,d=compact(X);W=[sp.Matrix([Q(L.get(i,0))for i in J])for J in I]
 C=[];pins=[];K0=Z.copy();exceptional=set()
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3
    M=matrices(Z,d,h);N,ref=const_norm(M,W[h]);P=W[a]*W[b].T*N.inv();Y=[A*N.inv()for A in M]
    D=[A*B-B*A for A,B in it.combinations(Y,2)]
    dK=sp.Matrix.hstack(*sp.Matrix.vstack(*D).nullspace());dL=sp.Matrix.hstack(*sp.Matrix.hstack(*D).T.nullspace())
    assert dK.cols==3 and dL.cols==3
    assert all(not any(U*V*dK)and not any(U.T*V.T*dL)for U,V in it.product(D,Y))
    print('h',h,'P annihK and L',not any(P*dK),not any(P.T*dL),flush=True)
    YY=[A+W[h][i]*z*P for i,A in enumerate(Y)]
    DD=[(A*B-B*A).applyfunc(sp.expand)for A,B in it.combinations(YY,2)]
    if not all(not any(A*dK)and not any(A.T*dL)for A in DD):return dict(no_uniform=True)
    W0=[*YY,*(sum((i**j*A for j,A in enumerate(YY)),sp.zeros(7))for i in range(1,6))]
    A=next((A*B-B*A for A,B in it.combinations(W0,2)if ((A*B-B*A).subs(z,0)).rank()==4)).applyfunc(sp.expand)
    cols=list(A.subs(z,0).rref()[1]);rows=list(A[:,cols].subs(z,0).T.rref()[1]);f=sp.Poly(A.extract(rows,cols).det(),z,domain=sp.QQ);assert f.nth(0)
    exceptional.update(sp.polys.polytools.ground_roots(f,z))
    for c,u in eigen(dK,Y):
      for e,v in eigen(dL,[A.T for A in Y]):
        if c==e and v.dot(u)and not any(P*u)and not any(P.T*v):
            F=[None]*3;F[h]=sp.Matrix(c)/v.dot(u);F[a]=u;F[b]=N.T*v
            pins.append(F)
            U0={q:Q(sp.prod(F[g][q[g]]for g in range(3)))for q in it.product(range(7),repeat=3)if all(F[g][q[g]]for g in range(3))}
            m.add(K0,U0,-1)
            break
      else:continue
      break
    else:return dict(no_uniform_pins=True)
    C.append(dict(axis=h,normal=[str(v)for v in ref],minor=str(f.as_expr())))
 assert len(pins)==3 and all(len({m.ray(dict(enumerate(A[h])))for A in pins})==3 for h in range(3))
 Q0={q:Q(sp.prod(W[g][q[g]]for g in range(3)))for q in it.product(range(7),repeat=3)if all(W[g][q[g]]for g in range(3))}
 # Find a reference subspace for the common family. The support dimension is constant or larger than five; project onto suitable exact 5 margins.
 J=marginal_pivots(K0);A0=[{i:j for j,i in enumerate(B)}for B in J];d=list(map(len,J));assert d==[5,5,5],d
 K1={tuple(A0[h][q[h]]for h in range(3)):v for q,v in K0.items()if all(q[h]in A0[h]for h in range(3))}
 W1=[sp.Matrix([W[h][i]for i in J[h]])for h in range(3)]
 gcd=None;cert=[]
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3;M=matrices(K1,d,h);v=const_norm(M,W1[h])
    if v is None:continue
    N,ref=v;P=W1[a]*W1[b].T*N.inv()
    YY=[A*N.inv()+W1[h][i]*z*P for i,A in enumerate(M)]
    for i,j in it.combinations(range(5),2):
        A=(YY[i]*YY[j]-YY[j]*YY[i]).applyfunc(sp.expand)
        for t in (0,1,-1,2,-2):
            cols=list(A.subs(z,t).rref()[1])[:3]
            if len(cols)<3:continue
            rows=list(A[:,cols].subs(z,t).T.rref()[1]);f=sp.Poly(A.extract(rows,cols).det(),z,domain=sp.QQ)
            gcd=f.monic()if gcd is None else sp.gcd(gcd,f).monic()
            cert.append(dict(h=h,pair=[i,j],rows=rows,cols=cols,minor=str(f.as_expr()),ref=[str(v)for v in ref]))
            break
        if gcd is not None and gcd.degree()==0:break
    if gcd is not None and gcd.degree()==0:break
 return dict(forced=C,exceptional=list(map(str,sorted(exceptional))),residual_gcd=str(gcd.as_expr())if gcd is not None else None,cert=cert)

def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 L={15:Q(1),20:Q(1)};F=[]
 for i,I in enumerate((range(7),range(7,14))):
    A=[F for j in I for F in M[j]];R=run(A,L)
    F.append(R);print('side',i,R,flush=True)
 with Path('FMM-A1475-shared-cube-uniform-spectral-peeling-result.json').open('x')as file:json.dump(F,file,indent=2)
if __name__=='__main__':main()
