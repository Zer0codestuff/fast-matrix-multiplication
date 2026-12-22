"""Exact rational endpoint jets and missing-pair dimensions for the local width22 integrations."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten,canon
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1445_exact_finite_flip_breakpoints import read
x,t=sp.symbols('x t')
def series(F,r):
    a=sp.cancel(F.subs(t,(x+r)if r!=sp.oo else 1/x));P=sp.series(a,x,0,5).removeO().expand()
    R={int(w.as_powers_dict().get(x,0)):Q(c)for w,c in P.as_coefficients_dict().items()if c}
    assert all(-4<=j<=4 for j in R)
    return R
def expansion(K,r):
    R=[];stamp=[]
    for j,F in enumerate(K):
        O=[]
        for W in F:
            L=co.defaultdict(dict)
            for i,z in W.items():
                for h,v in series(z,r).items():L[h][i]=v
            O.append(L)
        g=[min(q)for q in O];s=sum(g);stamp.append(g)
        for a,b in it.product(O[0],O[1]):
            if -a-b in O[2]:
                R.append([O[0][a],O[1][b],O[2][-a-b]])
    return R,stamp
def missing(S,K,r,h):
 a,b=(h+1)%3,(h+2)%3
 def norm0(W):
    L=co.defaultdict(dict)
    for i,z in W.items():
        for h,v in series(z,r).items():L[h][i]=v
    return L[min(L)]
 P=pivots(outer(norm0(F[a]),norm0(F[b]))for F in K)
 T=tensor(S);Q0=co.defaultdict(dict)
 for t0,v in T.items():Q0[t0[h]][36*t0[a]+t0[b]]=v
 V=pivots(residue(Z,P)for Z in Q0.values())
 return len(P),len(V)
def main():
 H0,S0=read('FMM-A1457-full-r153-core-variant-0.json');other=S0[:-21]
 H=json.loads(Path('FMM-A1468-nonlinear-rank22-bank-integration-result.json').read_text())
 W=[]
 for A in H['seeds']:
    if not A['valid']:continue
    n=A['seed'];h=A['axis'];K=[[{i:sp.sympify(v)for i,v in V}for V in F]for F in A['curve']]
    S=[[{i:Q(v.subs(t,0))for i,v in W.items()if v.subs(t,0)}for W in F]for F in K]
    roots=list(sp.polys.polytools.ground_roots(sp.Poly(sp.sympify(A['det']),t),t))
    for j,r in enumerate([*roots,sp.oo]):
        F,L=expansion(K,r);assert tensor(S)==tensor(F)
        U=shorten(F);assert tensor(U)==tensor(S)
        rank,m0=missing(S,K,r,h)
        print(n,h,r,'term valuations',collections.Counter(map(tuple,L)) if False else dict(co.Counter(map(tuple,L))),'jets width',len(F),'short width',len(U),'limiting pair',rank,'missing dimensions',m0,flush=True)
        M=dict(seed=n,bank=h,point=str(r),lval=L,raw=len(F),width=len(U),paired_rank=rank,missing=m0)
        W.append(M)
        if len(U)<=21:
            assert m.brent([*other,*U])==36**3
            m.dump_tape(f'FMM-A1469-boundary-seed-{n}-point-{j}-rank-{len(other)+len(U)}.json',[*other,*U],M.copy())
 with Path('FMM-A1469-local-rank22-laurent-boundaries-result.json').open('x')as file:json.dump(W,file,indent=2)
if __name__=='__main__':main()
