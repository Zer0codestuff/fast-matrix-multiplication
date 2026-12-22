"""Factor the central pencil determinant on every commutator-ideal branch and bridge coordinates."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1386_central_cycle_box_cover_all_marginals_full import setup
from fmm_a1390_central_rank_character_stack_certificates import load_mats

def main():
 H=json.loads(Path('FMM-A1389-aligned-seven-core-central-pencils-result.json').read_text())
 A=json.loads(Path('FMM-A1388-outer-kernel-alignment-certificate-result.json').read_text())['aligned']
 R=tables();Q,_=setup();Y=sp.symbols('y:6');x=sp.symbols('x:3');out=[]
 y0,y1,y2,y3,y4,y5=Y
 branches=[
    [{y0:0,y1:1},{y0:0,y2:0,y4:0},{y1:1,y3:0,y5:1}],
    [{y2:-1,y3:0},{y2:-1,y0:0,y4:0},{y1:0,y3:0,y5:0}],
    [{y0:0,y1:1},{y0:0,y2:0,y4:0},{y1:1,y3:0,y5:0}]]
 zeros=[
    [0,1,0,0,0,1],[0,0,-1,0,0,0],[0,1,0,0,0,0]]
 for h,W in enumerate(H['central']):
    I=H['pivots'][h];L=sp.Matrix([[sp.Rational(z)for z in row]for row in A[h]['aligned_kernel']]);B=sp.eye(9)[I,:]
    G=sp.Matrix.vstack(L,B).inv()[:,2:]
    assert B*G==sp.eye(7) and L*G==sp.zeros(2,7)
    K=sp.Matrix([[v[i]for i in I]for v,*_ in R[h]]);V=sp.Matrix.hstack(*K.nullspace()).T
    P=sp.Matrix([list(w)for w in Q[h]])*G
    U,s=P.T.gauss_jordan_solve(V.T);assert not s
    P0=U.inv().T
    assert P==P0*V
    def factor0(z):
        L=[]
        for f,e in sp.factor_list(z,*x)[1]:
            if f.free_symbols&set(x):
                d0=sp.Poly(f,*x).total_degree()
                z=sp.symbols('z:3')
                g=sp.factor(f.subs(dict(zip(x,P0.T*sp.Matrix(z))),simultaneous=True))
                if d0==1:
                    w=sp.Matrix([sp.Poly(f,*x).coeff_monomial(u)for u in x]);u=P0*w
                    L.append(dict(factor=str(f),mult=e,aligned=list(map(str,u)),aligned_poly=str(g),degree=d0))
                else:L.append(dict(factor=str(f),mult=e,aligned_poly=str(g),degree=d0))
        return L
    M=load_mats(W['matrices']);Z=load_mats(W['offset_directions'])
    E=[V+Y[2*i]*Z[0]+Y[2*i+1]*Z[1]for i,V in enumerate(M)]
    J=[]
    for q in branches[h]:
        W0=sum((u*V.subs(q)for u,V in zip(x,E)),sp.zeros(7))
        d=sp.factor(W0.det(method='domain-ge'))
        spec=factor0(d)
        print(h,q,'det factors',spec,flush=True)
        J.append(dict(sub={str(k):str(v)for k,v in q.items()},det=str(d),spec=spec))
    zz=dict(zip(Y,zeros[h]));Z0=sum((u*V.subs(zz)for u,V in zip(x,E)),sp.zeros(7))
    P1=Z0.subs(dict(zip(x,[2,3,7])));I0=list(P1.T.rref()[1]);J0=list(P1[I0,:].rref()[1]);assert len(I0)==len(J0)==6
    oo=sp.factor(Z0.extract(I0,J0).det());spec=factor0(oo)
    print(h,'singular fiber det factors',spec,flush=True)
    out.append(dict(h=h,mapping=[[str(v)for v in row]for row in P0.tolist()],families=J,singular=dict(sub=zeros[h],minor=[I0,J0],det=str(oo),spec=spec)))
 with Path('FMM-A1393-central-pencil-character-factor-patterns-result.json').open('x')as file:json.dump(out,file,indent=2,default=str)
if __name__=='__main__':main()
