"""Recompute exact lowrank-slice identities from the native Ballard formula."""
from pathlib import Path
from itertools import permutations
from sympy import Matrix,Poly,Rational,symbols,expand
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse, json,math
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('source',nargs='+')
a=P.parse_args()
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
    for w in range(3):
        for v in uu:
            terms.append([v[(j-w)%3].tolist() for j in range(3)])
expected={tuple(r['ids']):r['goal'] for r in json.loads(Path('C-FMM-308-Ballard-nine-lowrank-minor-candidates.json').read_text())['survivors']}
Z=[]
for src in a.source:
 for r in json.loads(Path(src).read_text()):
    ids=r['ids'];m=r['mode'];goal=expected[tuple(ids)]
    W=[]
    for j in range(3):
        V=Matrix([terms[t][(m+j)%3] for t in ids]).T
        pos=list(V.T.rref()[1]);W.append(V[pos,:])
    n,b,c=[q.rows for q in W];k=goal-n+2
    assert k==r.get('minor_size',r['power'])
    x=symbols('a:'+str(n))
    ll=[sum(u*v for u,v in zip(W[0].col(t),x)) for t in range(len(ids))]
    M=W[1]*Matrix.diag(*ll)*W[2].T
    C=Matrix([list(M.diff(v)) for v in x])
    assert C.rank()==n
    L=sum(Rational(u)*v for u,v in zip(r['linear'],x))
    assert L!=0 and len(r['linear'])==n
    S=0;cache={}
    for h in r['certificate']:
        ii,jj=map(tuple,h['minor']);assert len(ii)==len(jj)==k
        if (ii,jj) not in cache:
            cache[ii,jj]=sum((-1)**sum(p[t]>p[z] for t in range(k) for z in range(t+1,k))
                              *math.prod(M[i,jj[p[q]]] for q,i in enumerate(ii))
                              for p in permutations(range(k)))
        u=Rational(h['coeff'])*cache[ii,jj]
        assert k+sum(h['monomial'])==r['power']
        u*=math.prod(t**e for t,e in zip(x,h['monomial']))
        S+=u
    assert Poly(expand(L**r['power']-S),*x,domain='QQ').is_zero
    Z.append(dict(ids=ids,mode=m,dim_slice=n,power=r['power'],minor_size=k,num_minor_terms=len(r['certificate']),functional=str(L)))
Path(a.out).write_text(json.dumps(Z,indent=2))
print('verified',len(Z),'degrees',sorted(set(r['power'] for r in Z)),'max terms',max((r['num_minor_terms'] for r in Z),default=0))
