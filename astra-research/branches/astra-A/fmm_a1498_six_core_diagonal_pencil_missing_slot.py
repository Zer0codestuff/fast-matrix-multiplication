"""Use the single invisible product of a rank-five protected slice in a hypothetical rank-six CP."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1484_two_bridge_after_protected_pins import make
from fmm_a1475_shared_cube_uniform_spectral_peeling import matrices

def main():
 R=[]
 for j in range(2):
    T,F,B=make(j);d=[6]*3;z=sp.symbols('z:26');Y=T.copy();N=[]
    for h,A in F:
        for i in range(6):N.append([A[g]if g!=h else sp.eye(6)[:,i]for g in range(3)])
    N.extend(it.product(*B));assert len(N)==26
    for v,U in zip(z,N):
        for t in it.product(*(range(6)for _ in range(3))):
            if all(U[h][t[h]]for h in range(3)):Y[t]=Y.get(t,0)+v*sp.prod(U[h][t[h]]for h in range(3))
    exceptions=[];C=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3;W=sp.Matrix.hstack(*B[h],*(A[h]for g,A in F if h in A));Q=W.T.nullspace();V=matrices(T,d,h)
        D=[sum((u*V[k]for k,u in enumerate(q)),sp.zeros(6))for q in Q];A0=next(A for g,A in F if g==h);U=A0[a]*A0[b].T
        K=sp.Matrix.hstack(*D,U);L=sp.Matrix.vstack(*D,U)
        print('side',j,'h',h,'span of protected pencil B,C',K.rank(),L.rank(),flush=True)
        if K.rank()!=5 or L.rank()!=5:continue
        qs=[(a,K.T.nullspace()[0]),(b,L.nullspace()[0])]
        vars=[sum(z[6*h+k]*q[k]for k in range(6))for q in Q]
        x,y=sp.symbols('x y');G0=D[0]+vars[0]*U;G1=D[1]+vars[1]*U
        # The unique 5x5 pencil determinant up to constant uses a fixed supported row/column pair.
        A=sum((q*G for q,G in zip((x,y),(G0,G1))),sp.zeros(6));P=A.subs({x:2,y:3,**{v:5 for v in z}})
        col=list(P.rref()[1]);row=list(P[:,col].T.rref()[1]);assert len(row)==5
        p=sp.Poly(A.extract(row,col).det(),x,y);special=[v for u,v in p.terms()]
        exceptions.extend(special)
        c0=dict(h=h,exceptional=list(map(str,special)),checks=[])
        for g,q in qs:
            M0=matrices(Y,d,g);Q0=sum((v*A for v,A in zip(q,M0)),sp.zeros(6))
            dets=[]
            for I,J in it.product(it.combinations(range(6),2),repeat=2):
                k=sp.expand(Q0.extract(I,J).det())
                if k and (not k.free_symbols or len(dets)<10):
                    dets.append(dict(rows=I,cols=J,poly=str(k)))
            print('g',g,'mins',dets[:3],'constant uncond',[U for U in dets if not sp.sympify(U['poly']).free_symbols],flush=True)
            c0['checks'].append(dict(mode=g,alpha=list(map(str,q)),minors=dets))
        C.append(c0)
    print('exception all',len(exceptions),exceptions,flush=True)
    R.append(dict(side=j,pencils=C,exception_all=list(map(str,exceptions))))
 with Path('FMM-A1498-six-core-missing-slot-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
