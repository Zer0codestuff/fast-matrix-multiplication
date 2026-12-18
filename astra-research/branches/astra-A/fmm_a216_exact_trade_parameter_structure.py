"""Determine the structure of the A209->A213 exact integer transition."""
from fmm_a206_exact_native_basis_completion import *
from fmm_a209_local_hensel_2adic import ev
from fmm_a175_native_parity_matroid import indices
from flint import fmpz_mat

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('left',type=Path);p.add_argument('right',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 sh,E=data(a.left);h,F=data(a.right);assert h==sh and len(E)==len(F)==313 and all(x.denominator==1 for t in E+F for v in t for x in v)
 I=[i for i in range(len(E)) if E[i]!=F[i]];Z=[np.array([E[i][k] for i in I],dtype=np.int64) for k in range(3)];T=[np.array([F[i][k] for i in I],dtype=np.int64) for k in range(3)];A=[v-w for v,w in zip(T,Z)];assert not np.any(A[2]);
 P=ev([A[0],Z[1],Z[2]]);Q=ev([Z[0],A[1],Z[2]]);R=ev([A[0],A[1],Z[2]]);assert not np.any(P+Q+R)
 K=[int(x) for x in np.flatnonzero(P.ravel()|Q.ravel()|R.ravel())];M=fmpz_mat([[int(t.ravel()[k]) for t in (P,Q,R)] for k in K]) if K else fmpz_mat(0,3)
 G=defaultdict(list);B=[]
 for i in I:
    J=defaultdict(int)
    for t,s in ((F[i],1),(E[i],-1)):
        for k,w in sp((t,s),sh):J[k]+=int(w)
    W={k:v for k,v in J.items() if v};B.append(W)
    for k,w in W.items():G[k].append((len(B)-1,w))
 H=fmpz_mat([[next((w for q,w in V if q==j),0) for j in range(len(I))] for V in G.values()]);J,n=H.nullspace()
 # Each exact kernel direction over Q is checked as an integer coefficient vector.
 K0=[]
 for j in range(n):
    z=[int(J[i,j]) for i in range(len(I))];assert any(z);assert all(sum(z[i]*w for i,w in V)==0 for V in G.values());K0.append(z)
 out=dict(changed_terms=I,unchanged_third_mode=True,support_sizes_by_mode=[int(np.count_nonzero(w)) for w in A],
    separate_U_V_parameter_coefficient_rank=M.rank(),polynomial_coefficients_nonzero_cells=[int(np.count_nonzero(w)) for w in (P,Q,R)],
    term_difference_nullity=n,exact_nullspace=K0,
    scope='If parameter coefficient rank is two, uniform independent U,V interpolation has only the trivial endpoints; if rank one, the displayed equation family has a Möbius parameter. Nullity one for term differences means the observed endpoint switch does not split into smaller disjoint zero-sum term sets.')
 with a.out.open('x') as q:json.dump(out,q,indent=2);q.write('\n')
 print(out,flush=True)
if __name__=='__main__':main()
