"""Variable-reference necessary commutator minors along each individual bridge-coordinate cube."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1475_shared_cube_uniform_spectral_peeling import matrices
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import rankf
z=sp.Symbol('t')
def run(S,L):
 X=tensor(S);I=marginal_pivots(X);Z,d=compact(X);W=[sp.Matrix([Q(L[h].get(i,0))for i in J])for h,J in enumerate(I)]
 R=[];candidate=None
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3;M=matrices(Z,d,h)
    D0=W[a]*W[b].T
    A=[U+z*W[h][i]*D0 for i,U in enumerate(M)]
    rr=random.Random(1494+h);V=[sp.eye(7)[:,i]for i in range(7)]+[sp.Matrix([rr.randint(-3,3)for i in range(7)])for k in range(7)]
    L0=[]
    for q in (2,1,-1,3):
        co0=[q**j for j in range(7)];Q0=sum((x*U for x,U in zip(co0,M)),sp.zeros(7))
        if not Q0.det():continue
        c=sum(x*v for x,v in zip(co0,W[h]));O=Q0.inv()
        Delta=1+z*c*(W[b].T*O*W[a])[0];J=(Delta*O-z*c*O*D0*O).applyfunc(sp.expand)
        P=[sum((x*U for x,U in zip(v,A)),sp.zeros(7))for v in V]
        for i,j in it.combinations(range(len(P)),2):
            B=(P[i]*J*P[j]-P[j]*J*P[i]).applyfunc(sp.expand)
            for s in (1,-1,2,-2):
                U=B.subs(z,s);cols=list(U.rref()[1])[:5]
                if len(cols)<5:continue
                rows=list(U[:,cols].T.rref()[1]);f=sp.Poly(B.extract(rows,cols).det(method='domain-ge'),z,domain=sp.QQ)
                if f.is_zero:continue
                g=f.monic()if candidate is None else sp.gcd(candidate,f).monic()
                if candidate is None or g!=candidate:
                    candidate=g;L0.append(dict(ref=co0,ref_det=str(Q0.det()),delta=str(Delta),pair=[list(map(str,V[i])),list(map(str,V[j]))],rows=rows,cols=cols,minor=str(f.as_expr())))
                break
            if candidate is not None and (candidate.degree()<=0 or (candidate.degree()==1 and candidate.nth(0)==0)):break
        else:continue
        break
    R.append(dict(axis=h,minor_certificates=L0))
    if candidate is not None and (candidate.degree()<=0 or (candidate.degree()==1 and candidate.nth(0)==0)):break
 if candidate is None:return R,None,[],[]
 U=[]
 for f,e in candidate.factor_list()[1]:
    C=[]
    for h in range(3):
      a,b=(h+1)%3,(h+2)%3;M=matrices(Z,d,h)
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
 L0=json.loads(Path('FMM-A1479-mixed-bridge-subspace-result.json').read_text());L=[ [{int(j):Q(v)for j,v in W.items()}for W in U['part']]for U in L0];F=[]
 for i,I in enumerate((range(7),range(7,14))):
    A=[F for j in I for F in M[j]];R,g,U,L0=run(A,L[i])
    F.append(dict(side=i,cert=R,gcd=g,algebraic_screen=U,rational_candidates=L0))
    print(i,'gcd',g,'screen',U,'rat',L0,flush=True)
 with Path('FMM-A1494-bridge-cube-variable-reference-result.json').open('x')as file:json.dump(F,file,indent=2)
if __name__=='__main__':main()
