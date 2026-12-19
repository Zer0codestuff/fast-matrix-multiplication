"""Matrix multiplication involution: crossed pair contractions contradict odd biorthogonality."""
import argparse,glob,json
from pathlib import Path
from itertools import product
from sympy import Matrix,expand,symbols,sympify
from fmm_involution_hk_circuit import GX,HX,GY,HY,GZ,HZ,TRUTH
T=symbols('tau')

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    base=json.loads(Path('C-FMM-78-HK-coalescence-exact-seeds.json').read_text())
    segre={}
    for f in sorted(glob.glob('C-FMM-78-HK-coalescence-segre-*.json')):
        for d in json.loads(Path(f).read_text()):segre[d['id']]=d
    data=json.loads(Path('C-FMM-80-HK-coalesced-all-contraction-dimensions.json').read_text())
    o=[]
    for d in data:
        if not d['remaining']:continue
        i,j=d['id'],d['rect'];g=segre[i]['rectangles'][j]
        A,C=(base[i][k].copy() for k in ('A','C'))
        U=[list(map(sympify,g['A'][k])) for k in d['Aindices']]
        V=[list(map(sympify,g['C'][k])) for k in d['Cindices']]
        def new(P):return [expand(sum((1,T)[i]*P[i][j] for i in range(len(P)))) for j in range(6)]
        A.append(new(U));C.append(new(V))
        J=set(d['basis'])
        pairs=[k for k in range(12) if k not in d['fix']]
        # Contract A_{i=0,b=1} and C_{c=1,i=0}, preserving the other factors.
        p0,p1=1,3
        S={k for k in pairs if A[k][p0]};R={k for k in pairs if C[k][p1]}
        assert len(S)==len(R)==2 and S|R==J and len(S&R)==1
        # The observed nonzero coefficients have no root except tau=0, outside this open chart.
        assert all(not x.free_symbols or expand(x/T).is_constant() for x in [sympify(A[k][p0]) for k in S]+[sympify(C[k][p1]) for k in R])
        X=Matrix([[int(TRUTH[GX[p0],b,c]) for b in HY] for c in HZ])
        Y=Matrix([[int(TRUTH[a,b,GZ[p1]]) for b in HY] for a in HX])
        assert X.rank()==Y.rank()==1
        l=X.columnspace()[0];r=Y.columnspace()[0]
        assert (r.T*l)[0]!=0
        # To eliminate the shared representative, both pure target rows
        # have their other two Y coordinates exactly zero.
        assert not any(X[:,k]!=Matrix.zeros(3,1) for k in range(2,4))
        assert not any(Y[:,k]!=Matrix.zeros(3,1) for k in range(2))
        o.append(dict(id=i,rect=j,fix=d['fix'],triple=d['basis'],S=sorted(S),R=sorted(R),
                      A_alpha=[str(A[k][p0]) for k in sorted(S)],C_beta=[str(C[k][p1]) for k in sorted(R)],
                      A_target=list(map(str,l)),C_target=list(map(str,r)),pairing=str((r.T*l)[0]),excluded=True))
    Path(a.out).write_text(json.dumps(o,indent=2));print('verified crossed support contradiction in all',len(o),'remaining profiles')
