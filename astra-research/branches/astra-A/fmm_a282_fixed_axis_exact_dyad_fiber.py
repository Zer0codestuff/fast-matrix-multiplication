"""Linear parametrization of the entire fixed-axis slotwise dyad fiber, before rank-one minors."""
from pathlib import Path
from itertools import product
import argparse,json,math,sympy as sp,time,numpy as np
from fractions import Fraction as F
from flint import fmpz_mat, nmod_mat
from fmm_a281_fixed_axis_exact_subspace_tomography import pivots
from fmm_a06_quotient_flip import Elim
from fmm_a270_same_factor_simultaneous_semisimple import null_columns


def p_basis(B):
 J=Elim([{i:F(v) for i,v in enumerate(r) if v} for r in B]);return J

def coords(J,w,n):
 r,c=J.reduce({i:F(v) for i,v in enumerate(w) if v},trace=True);assert not r
 return [-c.get(i,F(0)) for i in range(n)]

def integer(v):
 T=[F(x) for x in v];m=math.lcm(*(x.denominator for x in T));r=[int(x*m) for x in T];q=math.gcd(*r);return [x//q for x in r]

def main():
 p=argparse.ArgumentParser();p.add_argument('tomo',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.tomo.read_bytes());T=json.loads(Path(Z['source']).read_bytes());ax=Z['fixed_axis'];H=Z['factor_subspace_bounds'];A=[np.array(T[k][275:],dtype=np.int64) for k in (H[0]['mode'],H[1]['mode'],ax)];R=len(A[0]);P=65521;I=[pivots(B,P) for B in A];D=[len(b) for b in I];U=[A[k][:,S] for k,S in enumerate(I)];C=[];variables=[];b=[];full=[];start=time.monotonic()
 for r in range(R):
    g=[[[int(t) for t in integer(z)] for z in G['slots'][r]['basis']] if G['slots'][r]['basis'] is not None else [[int(v) for v in x] for x in A[k][pivots(A[k].T,P)]] for k,G in enumerate(H)];
    for k in range(2):
       J0=p_basis([list(map(int,q)) for q in A[k][pivots(A[k].T,P)]]);
       for w in g[k]:coords(J0,w,len(I[k])) # bounds lie in original span and compact projection is injective
    full.append(g);B=[[list(x[q] for q in I[k]) for x in g[k]] for k in range(2)];v0=[coords(p_basis(B[k]),U[k][r].tolist(),len(B[k])) for k in range(2)]
    for i,j in product(range(len(B[0])),range(len(B[1]))):
       h={(x*D[1]+y)*D[2]+z:int(b0)*int(b1)*int(b2) for x,b0 in enumerate(B[0][i]) if b0 for y,b1 in enumerate(B[1][j]) if b1 for z,b2 in enumerate(U[2][r]) if b2};C.append(h);variables.append((r+275,i,j));b.append(v0[0][i]*v0[1][j])
 # Fix one independently certified modular row/column minor. Verify all coordinate kernels via exact integer arithmetic.
 n=len(C);use=sorted(set().union(*(set(d) for d in C)));T0=np.array([[d.get(i,0) for d in C] for i in use],dtype=np.int64);J=pivots(T0,P);K=pivots(T0[:,J].T,P);Q=sorted(set(range(n))-set(J));assert len(J)==len(K)
 E=fmpz_mat(T0[np.ix_(K,J)].tolist()).solve(fmpz_mat(T0[np.ix_(K,Q)].tolist()));N=[]
 for l,q in enumerate(Q):
    v=[F(0)]*n;v[q]=1
    for k,j in enumerate(J):v[j]=-F(str(E[k,l]))
    f=integer(v);assert not np.any(T0.astype(object)@np.array(f,dtype=object));N.append(v)
 R0=dict(source=Z['source'],tomography=str(a.tomo),fixed_axis=ax,variable_axes=[x['mode'] for x in H],compact_axes_indices=I,compact_dims=D,ambient_dyad_bases=full,affine_linear_variables=n,affine_linear_rank_exact=len(J),affine_linear_nullity=len(N),variables=variables,constant_point=list(map(str,b)),kernel_free_indices=Q,kernel_basis=[[ [i,str(x)] for i,x in enumerate(v) if x] for v in N],scope='Lossless reduction of all exact decompositions of the local tensor with these fixed assigned factors and frozen anchors: each original slot is replaced by a dyad matrix in the two certified factor subspaces. All linear equations are imposed exactly; rank≤1 minors still have to be imposed slotwise.' )
 print(dict(axis=ax,compact_dims=D,n=n,rank=len(J),nullity=len(N),elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x') as q:json.dump(R0,q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
