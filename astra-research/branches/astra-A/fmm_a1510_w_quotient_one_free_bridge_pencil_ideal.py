"""One-free-leg perturbation in the six-dimensional side quotient (necessary rank-eight ideal)."""
from pathlib import Path
import itertools as it,json,random,time
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1475_shared_cube_uniform_spectral_peeling import matrices
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project

def run(S,L,free,t0):
 Q0=sp.Matrix([[int(i in (15,20))for i in range(36)]]).nullspace()
 X={t:sp.Rational(v)for t,v in tensor(S).items()}
 for h in range(3):X=project(X,h,Q0)
 X={t:Q(v)for t,v in X.items()};I=marginal_pivots(X);Z,d=compact(X);n=6;assert d==(n,n,n)
 W=[sp.Matrix([sum(sp.Rational(v)*Q0[j][i]for i,v in L[h].items())for j in J])for h,J in enumerate(I)]
 g=(free+1)%3;a,b=(g+1)%3,(g+2)%3;M=matrices(Z,d,g);xx=sp.symbols('p:6');V=sp.Matrix(xx)
 D=V*W[b].T if a==free else W[a]*V.T
 rr=random.Random(1510+free);C=[sp.eye(n)[:,i]for i in range(n)]+[sp.Matrix([rr.randint(-2,2)for i in range(n)])for _ in range(10)]
 H=[];G=sp.groebner([], *xx, domain=sp.QQ);hm=[]
 def in_line(G):
    k=next(i for i,v in enumerate(W[free])if v)
    return all(G.reduce(p-W[free][i]*xx[k]/W[free][k])[1]==0 for i,p in enumerate(xx))
 for q in (2,1,-1,3):
    if time.monotonic()-t0>110:break
    ref=sp.Matrix([q**i for i in range(n)]);N=sum((v*A for v,A in zip(ref,M)),sp.zeros(n))
    if not N.det():continue
    O=N.inv();c=ref.dot(W[g]);dt=sp.expand(1+c*sp.trace(D*O));J=(dt*O-c*O*D*O).applyfunc(sp.expand)
    F=[sum((q*A for q,A in zip(u,M)),sp.zeros(n))for u in C];Q0c=[u.dot(W[g])for u in C]
    order=list(it.combinations(range(len(C)),2));rr.shuffle(order)
    for i,j in order:
      if time.monotonic()-t0>110:break
      X,Y=F[i],F[j];v,w=Q0c[i],Q0c[j];B=X*O*Y-Y*O*X
      cols=list(B.rref()[1]);rows=list(B[:,cols].T.rref()[1]);V0=((X+v*D)*J*(Y+w*D)-(Y+w*D)*J*(X+v*D)).applyfunc(sp.expand)
      assert all(sp.Poly(c,*xx).total_degree()<=1 for c in V0)
      if len(cols)>=5:
        J0=cols[:5];I0=list(B[:,J0].T.rref()[1]);K=[(I0,J0)]
      elif len(cols)==4:
        K=[(rows+[k],cols+[l])for k,l in it.product([k for k in range(n)if k not in rows],[l for l in range(n)if l not in cols])]
      else:continue
      for I0,J0 in K:
        f=sp.Poly(V0.extract(I0,J0).det(method='domain-ge'),*xx,domain=sp.QQ)
        if f.is_zero:continue
        f=f.monic().as_expr()
        if G.reduce(f)[1]==0:continue
        H.append(dict(ref=list(map(str,ref)),delta=str(dt),pair=[list(map(str,C[j]))for j in (i,j)],rows=I0,cols=J0,poly=str(f)))
        G=sp.groebner([sp.sympify(u['poly'])for u in H],*xx,domain=sp.QQ)
        if in_line(G):break
      if in_line(G) or len(H)>27:break
    if in_line(G):break
 print(free,'ideal',G.exprs,'subset bridge',in_line(G),flush=True)
 return dict(free=free,cert=H,basis=list(map(str,G.exprs)),subset_bridge=in_line(G),cube=[list(map(str,V))for V in W])
def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 E=json.loads(Path('FMM-A1479-mixed-bridge-subspace-result.json').read_text())
 t0=time.monotonic();R=[]
 for i,I in enumerate((range(7),range(7,14))):
    A=[F for j in I for F in M[j]];Z=[];L=[{int(j):Q(v)for j,v in W.items()}for W in E[i]['part']]
    for h in range(3):
        if time.monotonic()-t0>110:break
        print('side',i,'free',h,flush=True);Z.append(run(A,L,h,t0))
    R.append(dict(side=i,ideals=Z))
 with Path('FMM-A1510-w-quotient-one-free-bridge-ideal-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
