"""Find the exact correction when using E38 cubic reductions without physical columns."""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
from sympy import Matrix
from E38_odd_multishear_cubic_pair_identity import parts,dirs,U,Form
p=Path(__file__).resolve().parent
def run():
 J=__import__('json').load(open(p/'E38-odd-multishear-cubic-pair-identity.json'));Q=[]
 for R in J:
    D=defaultdict(int)
    for (a,b,c),w in R['terms']:
        B,C=parts((a,tuple(b),c),())
        for (i,u),(j,v) in product(B.items(),C.items()):D[i,j]+=w*u*v
    D={ij:w for ij,w in D.items() if w};A=Matrix([[D.get((i,j),0) for j in range(24)] for i in range(24)])
    assert all(D.get((i,4*e),0)==D.get((i,4*e+1),0) and D.get((i,4*e+2),0)==D.get((i,4*e+3),0) for e in range(6) for i in range(24))
    C=[((*dirs[i//4],i%4),(*dirs[j//4],j%4),w) for (i,j),w in D.items() if j%2==1]
    groups=Counter((i[:2],j[:2]) for i,j,w in C);print(V:=R['orientation'],'rank',A.rank(),'coeffs',len(C),'groups',groups,flush=True)
    for i,j,w in C:print(i,j,w)
    Q.append(dict(orientation=V,pair_rank=A.rank(),terms=C))
 (p/'E41-odd-full-triangle-cubic-rebate-residual.json').write_text(__import__('json').dumps(Q,indent=2)+'\n')
if __name__=='__main__':run()
