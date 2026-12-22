"""Finite exact specializations seek counterexamples to affine chart rank≥46; not a proof."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1240_pole_packet_ranks import rank_dense
from fmm_a1237_portal_native_shears import P
def main():
 H=json.loads(Path('FMM-A1340-symbolic-affine-unit-elimination-result.json').read_text());F=[]
 for row in H:
    x=sp.symbols(' '.join(row['x']));m,n=row['size']
    fx=sp.lambdify([list(x)],[sp.sympify(v)for i,j,v in row['residual']],modules='math',cse=True)
    loc=[(i,j)for i,j,v in row['residual']]
    R=co.Counter();Z=[];Q=[]
    for z in it.product(range(-1,2),repeat=len(x)):
        V=fx(z);M=[[0]*n for _ in range(m)]
        for (i,j),v in zip(loc,V):M[i][j]=v%P
        r=rank_dense(M)+row['pivots'];R[r]+=1
        if r<=45:
            M=sp.zeros(m,n)
            for (i,j),v in zip(loc,V):M[i,j]=v
            rr=M.rank()+row['pivots'];Z.append([z,rr,r])
            if rr<=45:Q.append([z,rr,r])
    F.append(dict(h=row['h'],counts=R,exceptions=Z,witness=Q))
    print(row['h'],dict(R),'exception',Q[:20],flush=True)
 with Path('FMM-A1341-symbolic-hyperplane-falsification-result.json').open('x')as file:json.dump(F,file)
if __name__=='__main__':main()
