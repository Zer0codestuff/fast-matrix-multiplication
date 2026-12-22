"""Use exact stabilizer to compress the affine direction chart to four polynomial variables."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1343_projector_multientry_unit_combinations import reduce
def main():
 H=json.loads(Path('FMM-A1343-projector-multientry-unit-combinations-result.json').read_text());R=[]
 for row in H:
    M=sp.zeros(*row['size']);x=sp.symbols(' '.join(row['x']));n=row['pivots']
    for i,j,z in row['residual']:M[i,j]=sp.sympify(z)
    for A,B in it.product((0,1),repeat=2):
        if row['h']==1:sub={x[0]:A,x[2]:B}
        else:sub={x[1]:A,x[3]:1+2*x[0]-x[2]+x[5]-B}
        y=[v for v in x if v not in sub]
        Q=M.subs(sub,simultaneous=True).applyfunc(sp.expand)
        p,V,I,J=reduce(Q,y,46-n)
        d=n+sum(z[0]=='pivot'for z in p)
        print(row['h'],A,B,'pivots',d,'extra ops',len(p),'residual',V.shape,'nonzeros',sum(bool(v)for v in V),flush=True)
        R.append(dict(h=row['h'],ab=[A,B],pivots=d,operations=p,residual=[[i,j,str(V[i,j])]for i,j in it.product(range(V.rows),range(V.cols))if V[i,j]],size=V.shape,x=list(map(str,y)),ell=row['ell']))
 with Path('FMM-A1345-normalized-chart-stabilizer-elimination-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
