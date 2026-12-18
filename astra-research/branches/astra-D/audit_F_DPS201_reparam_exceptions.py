"""Finite exact poles, vanishing terms, and marginal-incidence points of the moving residual."""
from collections import defaultdict, Counter
from itertools import product,combinations
from pathlib import Path
import json
from audit_F_DPS201_reparam_local_diagonal import K,u,x,ff,compact,zero,one,basis
import sympy as sp

def roots(q):return [str(x) for x in sp.Poly(q,x,domain=sp.QQ).ground_roots()] if q else []
def common_zero(L):
    P=None
    for f in L:
        if not f:continue
        G=sp.Poly(f.numer.as_expr(),x,domain=sp.QQ)
        P=G.monic() if P is None else P.gcd(G)
        if not P.degree():return []
    return None if P is None else roots(P.as_expr())

def mag(t):return str(t.as_expr())

def run():
    data=json.load(open('audit_F_DPS201_reparam_exact_result.json'))
    V=[[[ff(t) for t in f] for f in q] if q is not None else None for q in data['recovered_factors']]
    W={l:ff(z) for l,z in zip(product(range(8),repeat=3),data['target_local_tensor'])}
    H,E=compact(W)
    ids=[i for i,v in enumerate(V) if v is not None]
    poles=set()
    for i in ids:
        for F in V[i]:
            for q in F:poles.update(roots(q.denom.as_expr()))
    for v in W.values():poles.update(roots(v.denom.as_expr()))
    vanished=[];clash=[];inc=[];marginal_roots=[]
    for i in ids:
        for k in range(3):
            r=common_zero(V[i][k])
            if r:vanished.append((i,k,r))
            X0,Y0=E[k]
            M=[v for v in V[i][k]]
            Z=[M[a]-sum((b*M[c] for b,c in zip(row,X0) if b),zero) for a,row in enumerate(Y0)]
            rr=common_zero(Z)
            if rr is None or rr:inc.append((i,k,rr))
    for i,j in combinations(ids,2):
        for k in range(3):
            a,b=V[i][k],V[j][k]
            z=common_zero([a[r]*b[s]-a[s]*b[r] for r,s in combinations(range(8),2)])
            if z is None or z:clash.append((i,j,k,z))
    for k in range(3):
        q,p=(k+1)%3,(k+2)%3
        M=[]
        for i in range(4):
            row=[]
            for j,h in product(range(4),repeat=2):
                v=[0]*3;v[k]=i;v[q]=j;v[p]=h;row.append(H[tuple(v)])
            M.append(row)
        _,I=basis(list(map(list,zip(*M))))
        assert len(I)==4
        d=sp.Matrix([[a[i].as_expr() for i in I] for a in M]).det(method='domain-ge').cancel()
        rr=roots(d.as_numer_denom()[0])
        marginal_roots.append(dict(axis=k,certifying_determinant=str(sp.factor(d)),rational_roots=rr))
    out=dict(rational_poles=sorted(poles),vanishing_external_terms=vanished,external_factor_collisions=clash,marginal_incidence=inc,
             possible_marginal_rank_drops=marginal_roots)
    Path('audit_F_DPS201_reparam_exceptions_result.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out,flush=True)
if __name__=='__main__':run()
