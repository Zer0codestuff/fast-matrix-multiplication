"""Check uniform residual concision and derive simultaneous invisible-slot linear cuts."""
from pathlib import Path
import itertools as it,json,collections as co,random,time
import sympy as sp
from fmm_a1499_protected_pencil_cross_block_cuts import affine,native_blocks,matrix
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project

def ensure_concise(Y,Z):
    out=[]
    for h in range(3):
        F=matrix(Y,[6]*3,h)
        nz=[i for i in range(F.cols)if any(F[:,i])]
        fixed=[i for i in nz if not F[:,i].free_symbols]
        f=F[:,fixed];rp=list(f.rref()[1])if fixed else [];ii=[fixed[i]for i in rp]
        print('concision h',h,'nonzero columns',len(nz),'fixed rank',len(ii),flush=True)
        if len(ii)>6:raise AssertionError
        if len(ii)==6:out.append(dict(h=h,cols=ii,det=str(F[:,ii].det())));continue
        L=[];r=random.Random(1500+h)
        for J in it.combinations(nz,6-len(ii)):
            if len(set(J)|set(ii))==6:L.append([*ii,*J])
            if len(L)>10000:break
        r.shuffle(L)
        chosen=None;G=[]
        for J in L[:125]:
            A=F[:,J];det=sp.expand(A.det(method='berkowitz'))
            if not det:continue
            if not det.free_symbols:
                chosen=dict(h=h,cols=J,det=str(det));break
            if sp.Poly(det,*Z).total_degree()==1:G.append(det)
        if chosen:out.append(chosen)
        else:
            G=list(set(G));U=[]
            if G:
                A,b=sp.linear_eq_to_matrix(G,Z)
                if A.row_join(b).rank()>A.rank():U=list(map(str,G))
            out.append(dict(h=h,linear_inconsistency=U,fixed_rank=len(ii),nonzero=len(nz)))
        print('concise check',out[-1],flush=True)
    return out

def cuts(T,F,B,Z,Y,h):
    a,b=(h+1)%3,(h+2)%3;P,U,Q,l=native_blocks(T,F,B,h);V0=[]
    for I,J in [(0,1),(1,0),(2,3),(3,2)]:
        A=sp.Matrix.hstack(P[I],U).T.nullspace()if I<2 else sp.Matrix.hstack(*P,U).T.nullspace()if I==2 else list(sp.eye(6).columnspace())
        B0=sp.Matrix.vstack(P[J],U).nullspace()if J<2 else sp.Matrix.vstack(*P,U).nullspace()if J==2 else list(sp.eye(6).columnspace())
        T0=project(project(Y,a,A),b,B0);d=[6]*3;d[a]=len(A);d[b]=len(B0)
        V0.append(matrix(T0,d,h))
    A=sp.Matrix.hstack(*V0);nz=[i for i in range(A.cols)if any(A[:,i])];A=A[:,nz]
    E=[]
    for I in it.combinations(range(A.rows),2):
        for J in it.combinations(range(A.cols),2):
            q=sp.expand(A.extract(I,J).det())
            if q:E.append(q)
    return sorted(set(E),key=str),[sp.expand(sum(Z[6*h+k]*q[k]for k in range(6))-v)for q,v in zip(Q,l)]
def main():
 R=[]
 for j in range(2):
    T,F,B,Z,Y=affine(j);c0=ensure_concise(Y,Z);Q=[]
    for h in range(3):
        E,G=cuts(T,F,B,Z,Y,h);Q.append(dict(minors=list(map(str,E)),exceptions=list(map(str,G))))
        print(j,h,'all rank1 cuts minors',len(E),'linear',sum(sp.Poly(p,*Z).total_degree()==1 for p in E),'constant',[str(p)for p in E if not p.free_symbols],flush=True)
    R.append(dict(side=j,concise=c0,cuts=Q))
 with Path('FMM-A1500-concision-and-latent-cut-constraints-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
