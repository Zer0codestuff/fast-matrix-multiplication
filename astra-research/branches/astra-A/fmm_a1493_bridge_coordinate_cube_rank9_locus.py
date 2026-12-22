"""Exhaust exact scalar shared-cube redistributions using low-rank commutator pencils."""
from pathlib import Path
import itertools as it,json,collections as co,random
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import rankf
z=sp.Symbol('t')

def run(S,L):
 X=tensor(S);I=marginal_pivots(X);Z,d=compact(X);W=[sp.Matrix([Q(L[h].get(i,0))for i in J])for h,J in enumerate(I)]
 assert d==(7,7,7)and all(any(v)for v in W)
 R=[];candidate=None
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3;M=[sp.zeros(7)for _ in range(7)]
    for q,v in Z.items():M[q[h]][q[a],q[b]]=v
    N=sp.Matrix.hstack(*W[h].T.nullspace());R0=[sum((N[i,j]*M[i]for i in range(7)),sp.zeros(7))for j in range(N.cols)]
    M0=None;co=None
    for v in range(1,12):
        c=[v**i for i in range(len(R0))];A=sum((u*V for u,V in zip(c,R0)),sp.zeros(7))
        if A.det():M0=A;co=N*sp.Matrix(c);break
    if M0 is None:continue
    D=M0.inv();P=W[a]*W[b].T*D;Y=[M[i]*D+W[h][i]*z*P for i in range(7)]
    rr=random.Random(1478+h)
    V=[sp.eye(7)[:,i]for i in range(7)]+[sp.Matrix([rr.randint(-3,3)for i in range(7)])for k in range(5)]
    Y0=[sum((q*A for q,A in zip(w,Y)),sp.zeros(7))for w in V]
    pairs=list(it.combinations(range(len(V)),2))
    K=[(Y0[i]*Y0[j]-Y0[j]*Y0[i]).applyfunc(sp.expand)for i,j in pairs]
    assert all(sp.Poly(c,z).degree()<=1 for A in K for c in A)
    L0=[]
    for i,A in enumerate(K):
        for s in (1,-1,2,-2):
            B=A.subs(z,s);cols=list(B.rref()[1])
            if len(cols)<5:continue
            cols=cols[:5];rows=list(B[:,cols].T.rref()[1])
            f=sp.Poly(A.extract(rows,cols).det(method='berkowitz'),z,domain=sp.QQ);assert not f.is_zero
            L0.append(dict(pair=[list(map(str,V[j]))for j in pairs[i]],rows=rows,cols=cols,minor=str(f.as_expr())))
            if candidate is None:candidate=f.monic()
            else:candidate=sp.gcd(candidate,f).monic()
            break
        if candidate is not None and candidate.degree()<=0:break
    R.append(dict(axis=h,reference=[str(c)for c in co],ref_det=str(M0.det()),minor_certificates=L0))
    if candidate is not None and candidate.degree()<=0:break
 if candidate is None:return R,None,[],[]
 # Any remaining algebraic root must respect every coordinate commutator.
 U=[]
 for f,e in candidate.factor_list()[1]:
    C=[]
    for h in range(3):
      a,b=(h+1)%3,(h+2)%3;M=[sp.zeros(7)for _ in range(7)]
      for q,v in Z.items():M[q[h]][q[a],q[b]]=v
      M=[A+W[h][i]*z*W[a]*W[b].T for i,A in enumerate(M)]
      for c0 in range(1,6):
        T=sum((c0**i*A for i,A in enumerate(M)),sp.zeros(7));q=sp.Poly(T.det(),z,domain=sp.QQ).rem(f)
        if q.is_zero:continue
        qq=q.invert(f);D=(T.adjugate()).applyfunc(lambda W:sp.Poly(W,z,domain=sp.QQ).rem(f).as_expr())
        D=D.applyfunc(lambda W:sp.Poly(W*qq.as_expr(),z,domain=sp.QQ).rem(f).as_expr())
        Y=[(A*D).applyfunc(lambda W:sp.Poly(W,z,domain=sp.QQ).rem(f).as_expr())for A in M]
        for i,j in it.combinations(range(7),2):
            A=Y[i]*Y[j]-Y[j]*Y[i];v=rankf([[sp.Poly(x,z,domain=sp.QQ) for x in A.row(i0)]for i0 in range(7)],f)
            if v>=5:C.append([h,c0,i,j,v]);break
        break
      if C:break
    U.append(dict(factor=str(f.as_expr()),rejected=C))
 return R,str(candidate.as_expr()),U,[str(-f.nth(0)/f.nth(1))for f,e in candidate.factor_list()[1]if f.degree()==1 and any(x['factor']==str(f.as_expr())and not x['rejected']for x in U)]

def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 L0=json.loads(Path('FMM-A1479-mixed-bridge-subspace-result.json').read_text());L=[ [{int(j):Q(v)for j,v in W.items()}for W in U['part']]for U in L0]
 F=[]
 for i,I in enumerate((range(7),range(7,14))):
    A=[F for j in I for F in M[j]];R,g,U,L0=run(A,L[i])
    F.append(dict(side=i,cert=R,gcd=g,algebraic_screen=U,rational_candidates=L0))
    print(i,'gcd',g,'screen',U,'rat',L0,flush=True)
 with Path('FMM-A1493-bridge-coordinate-cube-rank9-locus-result.json').open('x')as file:json.dump(F,file,indent=2)
if __name__=='__main__':main()
