"""Recompute the literal compatible pins and exact wedge-flattening ranks of the six quotient tensors."""
from pathlib import Path
import collections as co,itertools as it,json
import sympy as sp
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
def file(x):return json.loads(Path(x).read_text())
def cv(x):return sp.Matrix(x).applyfunc(sp.Rational)
def main():
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 P={tuple(g['I']):g for g in file('FMM-A1746-new-small-core-rankone-pin-catalogue-result.json')};R=[]
 for g in file('FMM-A1754-mixed-pair-quotient-rank13-targets-result.json'):
    I=g['I'];J=g['winner'];assert J and J['lower']==8
    T,d=compact(tensor([S[i]for i in I]))
    F=[P[tuple(I)]['pins'][i]for i in J['pins']]
    W=[tuple(cv(w)if w is not None else None for w in p['paired'])for p in F]
    U=[cv(p['f'])for p in F];H=[p['h']for p in F]
    for i,(h,f,W0)in enumerate(zip(H,U,W)):
       a,b=(h+1)%3,(h+2)%3;N=sp.zeros(d[a],d[b])
       for t,v in T.items():N[t[a],t[b]]+=v*f[t[h]]
       assert N==W0[a]*W0[b].T and N.rank()==1
       for j,g in enumerate(H):
          if g!=h:assert not U[j].dot(W0[g])
    for h in range(3):
       G=[U[i]for i,k in enumerate(H)if k==h]
       if G:assert sp.Matrix.hstack(*G).rank()==len(G)
    B=[]
    for h in range(3):
       G=[W[i][h].T for i,k in enumerate(J['modes'])if k==h];assert all(k!=h for k,g in zip(H,J['modes'])if g==h)
       V=sp.Matrix.vstack(*G)if G else sp.zeros(0,d[h]);N=sp.Matrix.hstack(*V.nullspace()).T
       B.append(N)
    M0=co.defaultdict(lambda:sp.Rational(0))
    for t,v in T.items():
       for (a,x),(b,y),(c,z)in it.product(*[[(j,B[h][j,t[h]])for j in range(B[h].rows)if B[h][j,t[h]]]for h in range(3)]):
          M0[a,b,c]+=v*x*y*z
    X,e=compact({i:z for i,z in M0.items()if z});assert list(e)==J['shape']
    h=J['koszul'][0];a,b=(h+1)%3,(h+2)%3
    D=list(it.combinations(range(e[h]),2));oi={p:i for i,p in enumerate(D)}
    V=M(len(D)*e[b],e[h]*e[a])
    for t,z in X.items():
       for j in range(e[h]):
          if j==t[h]:continue
          k=oi[tuple(sorted((j,t[h])))]
          V[k*e[b]+t[b],j*e[a]+t[a]]+=Q(str(z))*(-1 if j<t[h] else 1)
    r=V.rank();assert r==29 and r>7*(e[h]-1)
    R.append(dict(I=I,pins=J['pins'],killing_modes=J['modes'],dimensions=e,koszul_rank=r,rank_one_cost=e[h]-1))
    print(I, 'literal pins',len(F),'dimension',e,'exact wedge rank',r,flush=True)
 with Path('FMM-A1755-independent-13-mixed-pin-quotient-replay-result.json').open('x')as out:json.dump(R,out,indent=2)
if __name__=='__main__':main()
