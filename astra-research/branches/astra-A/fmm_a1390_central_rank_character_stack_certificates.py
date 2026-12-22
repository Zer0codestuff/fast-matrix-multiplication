"""Certificate rank stacks of aligned central slice pencils under arbitrary edge completions."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1343_projector_multientry_unit_combinations import reduce

def load_mats(E):
 def make(S):
    M=sp.zeros(7)
    for i,j,z in S:M[i,j]=sp.Rational(z)
    return M
 return [make(S)for S in E]

def main():
 H=json.loads(Path('FMM-A1389-aligned-seven-core-central-pencils-result.json').read_text());R=[]
 for A in H['central']:
    h=A['h'];M=load_mats(A['matrices']);Y=load_mats(A['offset_directions'])
    C=[[[0,1,0],[0,0,1],[1,0,1]],[[1,0,0],[0,1,0],[0,0,1]],[[1,0,0],[0,1,0],[0,0,1]]][h]
    P=[]
    for L in C+[None]:
        J=[sp.eye(3)[:,i]for i in range(3)]if L is None else sp.Matrix([L]).nullspace()
        w=sp.symbols('y:'+str(2*len(J)))
        E=[sum((x*B for x,B in zip(u,M)),sp.zeros(7))+w[2*j]*Y[0]+w[2*j+1]*Y[1]for j,u in enumerate(J)]
        V=[sp.Matrix.vstack(*E),sp.Matrix.hstack(*E).T]
        Q=[]
        for X in V:
            p,T,I,K=reduce(X,w,7)
            Q.append(dict(pivots=sum(v[0]=='pivot'for v in p),symbolic_rank=T.rank()+sum(v[0]=='pivot'for v in p),operations=p,
                          residual=[[i,j,str(T[i,j])]for i,j in it.product(range(T.rows),range(T.cols))if T[i,j]],size=T.shape))
        print(h,L,[(u['pivots'],u['symbolic_rank'])for u in Q],flush=True);P.append(dict(line=L,sides=Q))
    R.append(dict(h=h,pencils=P))
 with Path('FMM-A1390-central-rank-character-stack-certificates-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
