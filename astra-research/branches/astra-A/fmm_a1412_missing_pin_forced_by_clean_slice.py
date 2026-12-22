"""Exact six clean rank-one slices; each ignores all four spectral rays in the complementary mode."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1334_independent_spectral_pin_replay import readtensor
def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];T=readtensor(H['residual']);S=tables()
 J=json.loads(Path('FMM-A1383-pair-pin-flattening-kernel-constraints-result.json').read_text());R=[]
 for idx,((a,i),(b,j)) in enumerate(J['edges']):
    c=3-a-b;u=sp.Matrix(S[a][i][0]);v=sp.Matrix(S[b][j][0])
    W=sp.Matrix(81,9,lambda i,k:T.get(tuple({a:i//9,b:i%9,c:k}[h]for h in range(3)),0))
    assert W.rank()==9
    B=sp.Matrix(list(u*v.T));q,p=W.gauss_jordan_solve(B);assert not p and W*q==B
    assert all(not q.dot(w[0])for w in S[c])
    R.append(dict(slot=idx,axes=[a,b,c],pairs=[[str(z)for z in r]for r in (u,v)],functional=list(map(str,q)),
                complementary_rays=[list(map(str,w[0]))for w in S[c]]))
    print(idx,(a,b,c),'gamma',list(q),flush=True)
 with Path('FMM-A1412-missing-pin-forced-by-clean-slice-result.json').open('x')as file:json.dump(R,file,indent=2);file.write('\n')
if __name__=='__main__':main()
