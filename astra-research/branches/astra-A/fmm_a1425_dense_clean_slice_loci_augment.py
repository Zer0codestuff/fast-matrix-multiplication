"""Find rational dense rank-one contraction rays from the exact slice locus equations."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1413_clean_slice_catalogue_new_cores import search,outer
from fmm_a1336_common_line_substitution import square_slices
from fmm_a1334_independent_spectral_pin_replay import readtensor
def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())
 D=json.loads(Path('FMM-A1423-exact-rankone-slice-loci-result.json').read_text());R=[]
 for idx in (1,4):
    T=next(A for A in H if A['idx']==idx);d=T['shape'];X=readtensor(T['residual']);V=[];proof=[]
    for h in range(3):
        n=d[h];x=sp.symbols('x:'+str(n));M=square_slices(X,d,h)
        Q=next(A for A in D if A['idx']==idx and A['h']==h);base=list(map(sp.sympify,Q['gd']))
        rays=[]
        for i in range(n):
            zero={**dict.fromkeys(x[:i],0),x[i]:1};a=x[i+1:]
            E=[z.subs(zero)for z in base];g=sp.groebner(E,*a,domain=sp.QQ)if a else None
            if (g is not None and g.exprs==[1])or (not a and any(E)):continue
            R0=sp.solve(g.exprs,a,dict=True)if g is not None else [{}]
            if not R0 and not any(g.exprs):R0=[{}]
            for D0 in R0:
                u=[x0.subs({**zero,**D0})for x0 in x]
                if not all(z.is_Rational for z in u):continue
                N=sum((z*A for z,A in zip(u,M)),sp.zeros(M[0].rows,M[0].cols));assert N.rank()==1
                b,c=(h+1)%3,(h+2)%3
                p,j=next((i,j)for i,j in it.product(range(N.rows),range(N.cols))if N[i,j])
                v=N[:,j];w=N[p,:]/N[p,j]
                Z={h:{i:z for i,z in enumerate(u)if z},b:{i:z for i,z in enumerate(v)if z},c:{i:z for i,z in enumerate(w)if z}}
                V.append((h,Z,outer(Z[b],Z[c],d[c])))
                rays.append([str(z)for z in u])
        print(idx,h,'rays',rays,'dense',[a for a in rays if sum(z!='0'for z in a)>4],flush=True)
        proof.append(dict(h=h,rays=rays))
    L,C=search(V,d)
    print(idx,'total',len(V),'clean',len(L),flush=True)
    F=[]
    for j in L:
        h,A,_=V[j]
        F.append(dict(contraction=h,vectors={g:{i:str(z)for i,z in u.items()}for g,u in A.items()}))
    R.append(dict(idx=idx,candidates=len(V),states=C,clean=F,proof=proof))
 with Path('FMM-A1425-dense-clean-slice-loci-augment-result.json').open('x')as file:json.dump(R,file,indent=2);file.write('\n')
if __name__=='__main__':main()
