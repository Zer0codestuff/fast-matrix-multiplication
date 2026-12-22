"""Audit both 10-product sides and their single-wire quotients; seek forced spectral profiles."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project

def flags(U):
 X,d=compact(U);F=[];R=X.copy()
 if d!=(7,7,7):return [],None
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3;M=[sp.zeros(7)for _ in range(7)]
    for t,v in X.items():M[t[h]][t[a],t[b]]=v
    ref,T=next((k,Z)for k in range(1,10)if (Z:=sum((k**i*A for i,A in enumerate(M)),sp.zeros(7))).det())
    Y=[A*T.inv()for A in M];Z=[U*V-V*U for U,V in it.combinations(Y,2)]
    K=sp.Matrix.hstack(*sp.Matrix.vstack(*Z).nullspace());L=sp.Matrix.hstack(*sp.Matrix.hstack(*Z).T.nullspace())
    s=L.cols;k=K.cols;invariant=(k==3 and s==3 and all(not any(V*U*K)for V,U in it.product(Z,Y)) and all(not any(V.T*U.T*L)for V,U in it.product(Z,Y)))
    D=dict(axis=h,nullspace=[k,s],preserved=invariant,base_det=str(T.det()))
    if invariant:
        # Saturated generic commutator on mixed contraction pairs, not just coordinate slices.
        W=[*Y,*(sum((i**k*A for k,A in enumerate(Y)),sp.zeros(7))for i in range(1,7))]
        rankcomm=max((U*V-V*U).rank()for U,V in it.combinations(W,2));assert rankcomm==4
        def eigen(B,L):
            W=[B.gauss_jordan_solve(A*B)[0]for A in L]
            for i in range(1,10):
                H=sum((i**k*A for k,A in enumerate(W)),sp.zeros(3))
                R=[]
                if any(len(z)!=1 for e,m,z in H.eigenvects())or len(H.eigenvects())!=3:continue
                for _,_,vs in H.eigenvects():
                    c=B*vs[0];j=next(j for j,v in enumerate(c)if v)
                    r=tuple((A*c)[j]/c[j]for A in L)
                    if any(A*c!=f*c for A,f in zip(L,r)):return []
                    R.append((r,c))
                return R
            return []
        E=eigen(K,Y);FF=eigen(L,[A.T for A in Y]);pin=[]
        for c,u in E:
            for d0,v in FF:
                if c!=d0 or not v.dot(u):continue
                J=[None]*3;J[h]=sp.Matrix(c)/v.dot(u);J[a]=u;J[b]=T.T*v
                F0=[{i:Q(v)for i,v in enumerate(W)if v}for W in J]
                pin.append([[[j,str(q)]for j,q in F.items()]for F in F0])
        D.update(comm4=rankcomm,pins=pin)
    F.append(D)
 return F,R
def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 C=m.evaluation(m.A['base']);I=[33,34,35,36,37,38,129,130,131,152]
 A=[F for j in range(7)for F in M[j]];B=[F for j in range(7,14)for F in M[j]]
 assert tensor(A)==tensor([C[i]for i in I])
 L={15:Q(1),20:Q(1)};P=sp.Matrix([[sp.Rational(L.get(i,0))for i in range(36)]]).nullspace()
 R=[]
 for n,U in enumerate((A,B)):
    X=tensor(U);E0=[]
    for J in [*it.combinations(range(3),1),*it.combinations(range(3),2),tuple(range(3))]:
        W={t:sp.Rational(v)for t,v in X.items()}
        for h in J:W=project(W,h,P)
        V,d=compact({t:Q(v)for t,v in W.items()});r,c=commutator(V,d,10);K=[]
        for h in range(3):
            for p in range(1,min(d[h],4)):
                l,v=koszul(V,d,h,p);r=max(r,l);K.append([h,p,l,v])
        print(n,J,d,r,flush=True)
        E0.append(dict(quotient=J,shape=d,lb=r,comm=c,koszul=K))
    F,Z=flags(X);print('spectral',n,F,flush=True)
    assert all(U['preserved'] and U['comm4']==4 and len(U['pins'])==1 for U in F)
    P0=[[{i:Q(v)for i,v in W}for W in U['pins'][0]]for U in F]
    assert all(len({m.ray(W[h])for W in P0})==3 for h in range(3))
    V=Z.copy();m.add(V,tensor(P0),-1)
    U,d=compact(V);r,c=commutator(U,d,10)
    r=max([r,*(koszul(U,d,g,p)[0]for g in range(3)for p in range(1,d[g]))])
    assert r>=7
    print('exact',n,'10 via residual',d,r,flush=True)
    R.append(dict(side=n,projection=E0,spectral=F,peeled_shape=d,peeled_lower=r,exact_rank=10))
 with Path('FMM-A1473-two-width10-sides-relative-spectral-v2-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
