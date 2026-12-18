"""Generate and sample exact A2+E12+C17 with the certified projected boundary."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,gzip,sys,json
from audit_E_partial_C17 import S,T,Partial,E,D,tagify
from materialize_E_C17 import emit
# The base import checked B_L with six cuts. Replace its last operator and clear cached states.
S.cuts.pop();S.raw.cache_clear()
sys.path.insert(0,str(E))
from replay_partial_cut import partial_cut
d=int(sys.argv[1]) if len(sys.argv)>1 else 20
n=2*d
r=json.load(next(E.glob(f'{n-5}x{n}x{n}_m*_Q_orbit_transport.recipe.json')).open())
base=T.construct.square(T.construct.read_lita(T.ROOT/'.local/ref/lita.py'),n)
work=T.replay.build(base,r)
L=T.labels(d);sc=json.load((E/'six-cut-partial-scout-d9.json').open());dd=sc['d']
Ca=sc['results'][4];axis,_,mode=Ca['cut'];assert (axis,mode)==(2,'col')
S.cuts.append(Partial(Ca,dd))
src=[list(range(n)) for _ in range(3)]
for q in r['steps']:
    if 'cut' in q:
        ax,i,_=q['cut'];src[ax].pop(i)
def move(x):
    a,b=divmod(x,dd)
    return a*d+(d-1 if b==dd-1 else b)
ptags={tagify(q) for q in Ca['pivot_tags']}
piv=[j for j in map(int,work.ids) if T.symbolic(L[j],d) in ptags]
x=src[2].index(move(Ca['original']));cols=[src[1].index(move(j)) for j in Ca['fixed_col_original']]
assert len(piv)==len(cols)
w=partial_cut(work,2,x,'col',piv,cols)
src[2].pop(x)
assert w.rank==work.rank-(5*(d-6)+31)
o=emit(w,d,src,6)
assert o['rank']==(8*d**3+36*d*d+34*d+12)//3-44*d-20
(D/f'materialize_E_A2_C17_d{d}_result.json').write_text(json.dumps(o,indent=2)+'\n')
