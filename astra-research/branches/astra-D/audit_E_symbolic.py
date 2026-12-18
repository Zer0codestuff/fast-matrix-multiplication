"""Audit symbolic five cuts without writing or executing the emitter in the E branch."""
from pathlib import Path
from collections import Counter
import json,itertools,sys,math
from fractions import Fraction as Q
import sympy as sp
H=Path(__file__).resolve().parent
E=H.parent/'astra-E'
sys.path.insert(0,str(E))
import five_cut_symbolic as S
import five_cut_transport as T

def F(q):return sp.cancel(q.numer.as_expr()/q.denom.as_expr())
def eq_patterns(tag,z,i):
    # Independently enumerate at the symbolic saturation size. Normal form
    # fixes all labels of the term and names the new labels by appearance.
    named=set(x for x in tag[1] if x>=6)
    d=S.DELETIONS[:i]
    def options(ax):
        removed={q for q,_ in d} if ax==0 else set()
        return [q for q in itertools.product(range(2), range(13)) if q not in removed]
    def canon(xs):
        a={};p=6+len(named)
        return tuple((b,j if j<6 or j in named else a.setdefault(j,p+len(a))) for b,j in xs)
    return {canon(pair) for pair in itertools.product(options(z),options((z+1)%3))}

S.init(5)
m=sp.Symbol('m')
Data=json.loads((E/'five-cut-death-seed.json').read_text())
N=2*(m+6);R=(N**3+9*N*N+17*N+12)/3
def tagify(tag):return (tag[0],tuple(tag[1]),tuple(tag[2]))
seen={};count=Counter();out=[]
for j,(stage,C) in enumerate(zip(Data['stages'],S.cuts,strict=True),start=1):
    B=[]
    for A,I in zip(C.blocks,(C.UI,C.DI),strict=True):
        n=len(A)
        # Exact two-sided inverse in the rational function field, no float samples.
        assert all(S.dot(A[k],[I[i][h] for i in range(n)])==int(k==h) for k,h in itertools.product(range(n),repeat=2))
        assert all(S.dot(I[k],[A[i][h] for i in range(n)])==int(k==h) for k,h in itertools.product(range(n),repeat=2))
        dens={sp.Poly(q.denom.as_expr(),m,domain=sp.QQ).monic().as_expr() for row in [*A,*I] for q in row}
        assert all(not [r for r in sp.polys.polytools.ground_roots(x,m) if r.is_Integer and r>=7] for x in dens)
        B.append(dict(size=n,denom=sorted(map(str,dens))))
    ref=Counter(T.symbolic(q,13) for q in T.labels(13))
    checks=0
    for t,z,c in stage:
        t=tagify(t); assert t not in seen; seen[t]=j
        assert t in ref and c==ref[t]
        qt=S.decode(t)
        assert tuple(sorted(set(a for a in qt[1] if a>=6)))==tuple(range(6,6+sum(a>=6 for a in qt[1])))
        assert z in (0,2)
        pat=eq_patterns(qt,z,j)
        assert pat==set(S.coords(qt,z,j)), (qt,z,j)
        k=sum(a>=6 for a in qt[1]); stab=3 if t[0]=='triangle_cube' and k==3 else 1
        assert c==math.prod(7-i for i in range(k))//stab
        count[k]+=Q(1,stab)
        assert all(S.co(j,z,qt,u,v)==0 for u,v in pat)
        checks+=len(pat)
    total=sp.expand(sum(sp.Rational(k)*sp.prod(m-i for i in range(n)) for n,k in count.items()))
    out.append(dict(stage=j,inverse_blocks=B,orbits=len(stage),coordinates=checks,
         cumulative_eliminated=str(total),rank_bound=str(sp.expand(R-total))))
    print(out[-1],flush=True)
assert len(seen)==284 and count=={0:245,1:39}
assert sp.expand(total-(39*(m+6)+11))==0
result={'independent_equality_coordinate_patterns':out,'dead_unique_orbit_types':len(seen),'total_coordinate_checks':sum(x['coordinates'] for x in out)}
(H/'audit_E_symbolic_result.json').write_text(json.dumps(result,indent=2)+'\n')
