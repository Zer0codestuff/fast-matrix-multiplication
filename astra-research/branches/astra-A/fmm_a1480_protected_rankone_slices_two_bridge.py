"""Find exactly protected rank-one slices under arbitrary two-direction boundary shifts."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1426_dense_rankone_scalar_block_peeling import slice_locus
from fmm_a1413_clean_slice_catalogue_new_cores import search,outer
from fmm_a1475_shared_cube_uniform_spectral_peeling import matrices

def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 E=json.loads(Path('FMM-A1479-mixed-bridge-subspace-result.json').read_text());W={15:Q(1),20:Q(1)};Z=[]
 for i,I in enumerate((range(7),range(7,14))):
    A=[F for j in I for F in M[j]];X=tensor(A);U,d=compact(X);P=marginal_pivots(X);C=[];bounds=[]
    for h in range(3):
        v={int(k):Q(q)for k,q in E[i]['part'][h].items()};V=sp.Matrix([[p.get(j,0)for j in P[h]]for p in (v,W)]);assert V.rank()==2
        B=sp.Matrix.hstack(*V.nullspace());D0=matrices(U,d,h)
        M0=[sum((w*F for w,F in zip(B[:,j],D0)),sp.zeros(7))for j in range(B.cols)]
        for t in slice_locus(M0):
            q=B*sp.Matrix(t);L=sum((v*F for v,F in zip(q,D0)),sp.zeros(7));assert L.rank()==1
            r,k=next((r,k)for r,k in it.product(range(7),repeat=2)if L[r,k]);F={h:{j:v for j,v in enumerate(q)if v}}
            a,b=(h+1)%3,(h+2)%3
            F[a]={j:v for j,v in enumerate(L[:,k])if v};F[b]={j:v/L[r,k]for j,v in enumerate(L[r,:])if v}
            C.append((h,F,outer(F[a],F[b],7)))
        bounds.append(len([g for g,v,w in C if g==h]))
    I0,n=search(C,d);H1=[C[j]for j in I0]
    print(i,'protected rays per axis',bounds,'clean together',len(H1),flush=True)
    Z.append(dict(side=i,counts=bounds,clean=[dict(h=h,vectors={h0:{i:str(q)for i,q in V.items()}for h0,V in A.items()})for h,A,_ in H1]))
 with Path('FMM-A1480-protected-rankone-slices-result.json').open('x')as file:json.dump(Z,file,indent=2)
if __name__=='__main__':main()
