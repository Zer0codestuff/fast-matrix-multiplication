"""Cross-channel Jacobian of the actual physical common-form 60-term quartet."""
import itertools,json
from pathlib import Path
import flint
C=json.load(open('FMM-A884-verify-five-outer-cell-algebras.json'))['results']
F=json.load(open('FMM-A892-quad-common-seed0-full313.json'))
I=[0,1,2,4];D=63
def val(s,i,J=None):
    v=[int(x)for x in F[s][i]]
    return v if J is None else [v[j]for j in J]
T=[]
for a,b in itertools.permutations(I,2):
    K=C[a]['slots'];H=C[b]['slots'];Q=C[b]['pivot_coordinates'][0];R=C[a]['pivot_coordinates'][2];cols=[]
    for i,k in itertools.product(K,range(6)):
        v=val('v',i);w=val('w',i,R)
        cols.append([int(r==k)*v[s]*w[t]for r,s,t in itertools.product(range(6),range(D),range(6))])
    for i,k in itertools.product(H,range(6)):
        v=val('v',i);u=val('u',i,Q)
        cols.append([int(t==k)*v[s]*u[r]for r,s,t in itertools.product(range(6),range(D),range(6))])
    B=[(p,flint.nmod_mat([[x%p for x in z]for z in cols],p).rank())for p in (2,101)]
    assert B[1][1]==180
    print('source',a,'destination',b,'ranks',B,flush=True)
    T.append(dict(row_block=b,col_block=a,columns=len(cols),ranks=B))
with Path('FMM-A897-coupled-quad-cross-jacobian.json').open('x')as f:
    json.dump(T,f,indent=2);f.write('\n')
