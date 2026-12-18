"""Find the mixed-valuation Koszul rank of the sole initially available cross packet."""
from pathlib import Path
from itertools import product,combinations
import contextlib,io,json
from verify_tensor import read
from invariant_gauge import val3,norm
with contextlib.redirect_stdout(io.StringIO()):
 from packet_principal_rank2 import chart
 from packet_koszul import rref
def matrix(T,ax,dims):
    b,c=(ax+1)%3,(ax+2)%3;n=dims[ax]
    W=list(combinations(range(n),2));K=[[0]*(n*dims[b]) for _ in range(len(W)*dims[c])]
    for a,v in T.items():
        for j in range(n):
            if a[ax]!=j:
                i=W.index(tuple(sorted((a[ax],j))))*dims[c]+a[c]
                k=j*dims[b]+a[b]
                K[i][k]+=v if a[ax]<j else -v
    return K
f=Path('../astra-A/FMM-A36-target-first-scheme.json');_,tt,_,_,h=read(f)
T=[norm(a,w) for w,*a in tt]
results=[]
for ids in [[65,117,147,306,287]]:
    weights=[T[j][0] for j in ids];assert list(map(val3,weights))==[-2,-1,-1,-1,-1]
    C=[chart([T[j][1][k] for j in ids]) for k in range(3)]
    d=[len(x[0]) for x in C]
    A=list(product(*(range(n) for n in d)))
    def tensor(q):
        return {a:C[0][q][a[0]]*C[1][q][a[1]]*C[2][q][a[2]] for a in A}
    P0={a:int(9*weights[0])*v for a,v in tensor(0).items()}
    R={a:0 for a in A}
    for i,w in enumerate(weights[1:],1):
        for a,v in tensor(i).items():R[a]+=int(3*w)*v
    S=[]
    for ax in range(3):
        M=matrix(P0,ax,d);N=matrix(R,ax,d)
        U=[i for i in range(len(M)) if not any(M[i])];V=[j for j in range(len(M[0])) if not any(t[j] for t in M)]
        J=[[N[i][j] for j in V] for i in U]
        r=rref(J)
        u=len(M)-len(U);assert len(M[0])-len(V)==u==d[ax]-1
        L=u+r['rank']
        s=dict(wedge_axis=ax,shape=[len(M),len(M[0])],one_atom_rank=d[ax]-1,unit_pivots=u,divisible_by_3_pivots=r['rank'],lower_rank=L,
            lower_dirty_terms=(L+d[ax]-2)//(d[ax]-1),
            unit_rows=[i for i in range(len(M)) if i not in U],unit_cols=[j for j in range(len(M[0])) if j not in V],
            principal_rows=[U[i] for i in r['basis_rows']],principal_cols=[V[j] for j in r['basis_cols']],quotient=J)
        S.append(s)
    results.append(dict(ids=ids,dims=d,charts=C,results=S))
    print(ids,d,[(q['lower_rank'],q['lower_dirty_terms']) for q in S])
Path('packet_287_koszul_result.json').write_text(json.dumps(dict(sha=h,rows=results),indent=2)+'\n')
