"""Necessary clean residual rank in pair-quotients, invariant under simple-pole lifts."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import contextlib,io,json,sys,math
import numpy as np
from verify_tensor import read
from invariant_gauge import val3,norm
with contextlib.redirect_stdout(io.StringIO()):
 from packet_six_tangent_rank import flatten,echelon
 from packet_six_hensel import coordinates as cin
sys.path.insert(0,str(Path('../astra-A').resolve()))
from fmm_a26_integral_smith_basis import smith
F=Path('FMM-D13-313-35-dirty-scheme.json');dims,T,_,_,h=read(F)
T=[norm(f,w) for w,*f in T]
Q0=json.load(open('packet_18_residue_result.json'))['rows'][1]['ids']
N=[dims[k]*dims[(k+1)%3] for k in range(3)]
out=[]
for ids in ([j for j in Q0 if val3(T[j][0])<0],Q0):
    R=[];U=[]
    for ax,n in enumerate(N):
        V=[dict(T[j][1][ax]) for j in ids]
        s,B,C=smith([[v.get(i,0) for v in V] for i in range(n)])
        R.append([[s[i]*c[j] for i,c in enumerate(C)] for j in range(len(V))]);U.append(B)
    d=[len(r[0]) for r in R];ones={}
    Z=np.zeros(d,dtype=np.int64)
    for z in product(*(range(k) for k in d)):
        v=sum(3*T[j][0]*R[0][i][z[0]]*R[1][i][z[1]]*R[2][i][z[2]] for i,j in enumerate(ids))
        assert v.denominator==1
        Z[z]=int(v);ones[z]=int(v)%3
    F0=[flatten(ones,ax,d) for ax in range(3)]
    PW=[];ds=[]
    for j in range(3):
        F=F0[j];rows=[]
        for i,v in enumerate(F):
            if len(echelon([F[k] for k in rows]+[v]))>len(rows):rows.append(i)
        M=[cin(f,[F[i] for i in rows]) for f in F]
        E=[]
        for i in range(d[j]):
            if i in rows:continue
            u=[0]*d[j];u[i]=1
            for k,q in zip(rows,M[i]):u[k]=-q if q<2 else 1
            E.append(u)
        W=np.asarray(E,dtype=np.int64)
        ds.append(len(rows));PW.append(W)
    V=[]
    for p,q in combinations(range(3),2):
        X=[np.eye(k,dtype=np.int64) for k in d];X[p]=PW[p];X[q]=PW[q]
        H=np.einsum('ai,bj,ck,ijk->abc',*X,Z)
        assert np.all(H%3==0)
        H=H//3%3
        r=[len(echelon(np.moveaxis(H,k,0).reshape(H.shape[k],-1))) for k in range(3)]
        V.append(dict(pair=[p,q],shape=H.shape,rank=r,projected_tensor=H.tolist()))
    ans=dict(ids=ids,ambient_shape=d,residue_support=ds,rows=V)
    print('ids',len(ids),'dims',d,'support',ds,[(r['pair'],r['rank']) for r in V],flush=True)
    out.append(ans)
Path('packet_18_carry_quotients_result.json').write_text(json.dumps(dict(sha=h,rows=out),indent=2)+'\n')
