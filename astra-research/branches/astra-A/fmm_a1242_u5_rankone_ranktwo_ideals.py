"""Small exact slice-determinantal charts for the u5^1 pole packet."""
import itertools as it,json,sys
from pathlib import Path
import sympy as sp
from fmm_a1241_u5_one_external_direction import matrix_slices
def get(r):
    X,d=matrix_slices();x=sp.symbols('a:i') if False else sp.symbols('x:9')
    A=sp.zeros(d[1],d[2])
    for (i,j,k),c in X.items():A[j,k]+=c*x[i]
    eq=set()
    for I,J in it.product(it.combinations(range(d[1]),r),it.combinations(range(d[2]),r)):
        B=A.extract(I,J)
        v=sp.Poly(B.det(method='berkowitz'),*x)
        if not v.is_zero:eq.add(v.monic().as_expr())
    print('minors',r,len(eq),flush=True)
    return A,x,sorted(eq,key=str)
def main():
    r=int(sys.argv[1]); A,x,E=get(r)
    g=sp.groebner(E,*x,domain=sp.QQ,order='grevlex',method='f5b')
    print('basis',len(g.polys),flush=True)
    data=dict(matrix=[[str(e)for e in A.row(j)]for j in range(A.rows)],minor_size=r,minors=len(E),groebner=list(map(str,g.exprs)))
    with Path(f'FMM-A1242-u5-packet-minors-{r}.json').open('x')as file:json.dump(data,file,indent=2);file.write('\n')
if __name__=='__main__':main()
