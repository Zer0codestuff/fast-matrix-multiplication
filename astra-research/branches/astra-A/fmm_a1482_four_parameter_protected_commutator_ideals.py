"""Exact four-parameter slice perturbation constraints for the two mixed bridge envelope."""
from pathlib import Path
import itertools as it,json,random,time,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1475_shared_cube_uniform_spectral_peeling import matrices

def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 E=json.loads(Path('FMM-A1479-mixed-bridge-subspace-result.json').read_text());W={15:Q(1),20:Q(1)};Z=[]
 tt=time.monotonic();xx=sp.symbols('p:4');rr=random.Random(1482)
 D0=sp.Matrix(2,2,xx)
 for i,I in enumerate((range(7),range(7,14))):
    A=[F for j in I for F in M[j]];X=tensor(A);U,d=compact(X);P=marginal_pivots(X)
    V=[{int(k):Q(q)for k,q in E[i]['part'][h].items()}for h in range(3)]
    H=[sp.Matrix([[W.get(j,0)for j in P[h]],[V[h].get(j,0)for j in P[h]]])for h in range(3)]
    for h in range(3):
      if time.monotonic()-tt>115:break
      a,b=(h+1)%3,(h+2)%3;B=sp.Matrix.hstack(*H[h].nullspace());A=matrices(U,d,h)
      W0=[sum((q*L for q,L in zip(B[:,j],A)),sp.zeros(7))for j in range(5)]
      N,co0=next((Z,sp.Matrix([k**j for j in range(5)]))for k in range(1,12)if (Z:=sum((k**j*A for j,A in enumerate(W0)),sp.zeros(7))).det())
      O=N.inv();Y=[V*O for V in A];D1=H[a].T*D0*H[b]*O
      P0=H[h].gauss_jordan_solve(sp.eye(2));Y0=P0[0].subs(dict.fromkeys(P0[1],0))
      done=0
      for col in range(2):
        if time.monotonic()-tt>115:break
        u=Y0[:,col];S0=sum((q*V for q,V in zip(u,Y)),sp.zeros(7))+D1
        L=[V*O for V in W0]
        G=[];cert=[];g=sp.groebner([], *xx, domain=sp.QQ)
        for k in range(70):
            if time.monotonic()-tt>115:break
            y=[rr.randint(-2,2)for j in range(5)];t=[rr.randint(-2,2)for j in range(5)]
            V=sum((c*X for c,X in zip(y,L)),sp.zeros(7));W00=S0+sum((c*X for c,X in zip(t,L)),sp.zeros(7))
            F=(W00*V-V*W00).applyfunc(sp.expand)
            f0={p:rr.randint(-2,2)for p in xx}
            q=F.subs(f0);J=list(q.rref()[1])
            if len(J)<5:continue
            R=list(q[:,J[:5]].T.rref()[1]);J=J[:5]
            p=sp.Poly(F.extract(R,J).det(method='berkowitz'),*xx,domain=sp.QQ)
            if p.is_zero:continue
            p=p.monic().as_expr()
            if g.reduce(p)[1]==0:continue
            cert.append(dict(y=y,x=t,rows=R,cols=J,poly=str(p)))
            G.append(p);g=sp.groebner(G,*xx,domain=sp.QQ)
            if len(g.exprs)==4 and set(g.exprs)==set(xx):break
            if len(G)>28:break
        print(i,h,col,'equations',len(G),'basis',g.exprs,flush=True)
        Z.append(dict(side=i,axis=h,col=col,basis=list(map(str,g.exprs)),minors=cert,reference=list(map(str,co0)),complement=list(map(str,u))))
        if len(g.exprs)==4 and set(g.exprs)==set(xx):done+=1
      if done==2:break
 with Path('FMM-A1482-protected-commutator-ideals-result.json').open('x')as file:json.dump(Z,file,indent=2)
if __name__=='__main__':main()
