"""Exact rank-nine necessary ideal for a shift u⊗W⊗W (free u in any mode)."""
from pathlib import Path
import itertools as it,json,random,time
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1475_shared_cube_uniform_spectral_peeling import matrices,const_norm

def run(S,L,free,t0):
 X=tensor(S);I=marginal_pivots(X);Z,d=compact(X);W=[sp.Matrix([Q(L.get(i,0))for i in J])for J in I]
 g=(free+1)%3;a,b=(g+1)%3,(g+2)%3;M=matrices(Z,d,g);N,ref=const_norm(M,W[g])
 O=N.inv();Y=[A*O for A in M];xx=sp.symbols('p:7');V=sp.Matrix(xx)
 A0=(V*W[b].T if a==free else W[a]*V.T)*O
 rr=random.Random(1504+free);C=[sp.eye(7)[:,i]for i in range(7)]+[sp.Matrix([rr.randint(-2,2)for i in range(7)])for _ in range(12)]
 F=[sum((q*A for q,A in zip(u,Y)),sp.zeros(7))for u in C];Q0=[u.dot(W[g])for u in C];H=[];G=sp.groebner([], *xx, domain=sp.QQ)
 order=list(it.combinations(range(len(C)),2));rr.shuffle(order)
 done=False
 for i,j in order:
    if time.monotonic()-t0>110:break
    B=F[i]*F[j]-F[j]*F[i];q=F[j]*Q0[i]-F[i]*Q0[j]
    if not any(q):continue
    cols=list(B.rref()[1]);rows=list(B[:,cols].T.rref()[1])
    if len(cols)!=4:continue
    V=(B+A0*q-q*A0).applyfunc(sp.expand)
    for k,l in it.product([k for k in range(7)if k not in rows],[l for l in range(7)if l not in cols]):
        I=rows+[k];J=cols+[l]
        f=sp.Poly(V.extract(I,J).det(method='domain-ge'),*xx,domain=sp.QQ)
        if f.is_zero:continue
        f=f.monic().as_expr()
        if G.reduce(f)[1]==0:continue
        H.append(dict(pair=[list(map(str,C[j]))for j in (i,j)],rows=I,cols=J,poly=str(f)))
        G=sp.groebner([sp.sympify(u['poly'])for u in H],*xx,domain=sp.QQ)
        if all(G.reduce(p-W[free][k]*xx[next(i for i,v in enumerate(W[free])if v)]/next(v for v in W[free]if v))[1]==0 for k,p in enumerate(xx)):
            done=True;break
    if done or len(H)>25:break
 print(free,'ref',list(map(str,ref)),'basis',G.exprs,'subset shared',done,flush=True)
 return dict(free=free,ref=list(map(str,ref)),cert=H,basis=list(map(str,G.exprs)),subset_shared_wire=done)
def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 L={15:Q(1),20:Q(1)};t0=time.monotonic();R=[]
 for i,I in enumerate((range(7),range(7,14))):
    A=[F for j in I for F in M[j]];Z=[]
    for h in range(3):
        if time.monotonic()-t0>110:break
        print('side',i,'free',h,flush=True);Z.append(run(A,L,h,t0))
    R.append(dict(side=i,ideals=Z))
 with Path('FMM-A1504-one-free-leg-perturbation-ideal-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
