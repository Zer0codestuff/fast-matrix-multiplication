"""E09: transport invariant five-cut pivot families by symbolic LITA indices."""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from pathlib import Path
import gzip, json, sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(ROOT))
import construct
import replay


def labels(d):
    out=[]
    for tri in combinations(range(d+1),3):
        for i,j,k in permutations(tri):
            ordered=i<j<k or i>j>k
            for b in (0,3):
                if ordered:out.append(('triangle_cube',(i,j,k),(b,)))
                out.append(('triangle',(i,j,k),(b,)))
    for i,j in combinations(range(d),2):
        for u,v in ((i,j),(j,i)):
            for k in range(6 if (u,v)==(0,1) else 12):out.append(('edge',(u,v),(k,)))
    for i in range(d):
        for j in range(26):out.append(('boundary',(i,),(j,)))
    for i in range(10):out.append(('center',(),(i,)))
    return out


def vtag(i,d,seen):
    if i<5:return 'f'+str(i)
    if i==d-1:return 'L'
    if i==d:return 'X'
    if i not in seen:seen[i]=len(seen)
    return 'v'+str(seen[i])


def symbolic(label,d):
    part,v,slot=label
    def rec(V):
        seen={};return tuple(vtag(x,d,seen) for x in V)
    if part=='triangle_cube':
        # The three cyclic reindexings give the same cube line. All others
        # have ordered vertex roles in the corresponding tagged formula.
        v0=min(rec(v[i:]+v[:i]) for i in range(3))
    else:v0=rec(v)
    return part,v0,slot


def get_seed():
    recipe=json.load(gzip.open(ROOT/'recipes.json.gz','rt'))
    s=recipe['25x30x30_m11271_Q.txt.gz'];d=s['n']//2
    z=[symbolic(v,d) for v in labels(d)]
    seeds=[]
    for idx, step in enumerate(t for t in s['steps'] if 'cut'in t):
        allow={z[i] for i in step['pivots']}
        found=[i for i,k in enumerate(z) if k in allow]
        assert set(found)==set(step['pivots'])
        seeds.append(allow)
    return seeds,recipe


def cut_recipe(d,seeds):
    Z=[symbolic(v,d) for v in labels(d)];n=2*d
    assert len(Z)==int(n**3/3+3*n*n+17*n/3+4+1e-4)
    shapes=((0,d+2,'row'),(0,2,'col'),(0,d+1,'row'),(0,2,'col'),(0,d-2,'row'))
    out=[]
    for cut,S in zip(shapes,seeds):
        pivots=[i for i,x in enumerate(Z) if x in S]
        assert len(pivots)==n
        out.append(dict(cut=cut,pivots=pivots,square_ids=True))
    return out


def check_known(seeds,recipes):
    selection=['21x26x26_m7513_Q.txt.gz','23x28x28_m9268_Q.txt.gz','25x30x30_m11271_Q.txt.gz','27x32x32_m13538_Q.txt.gz']
    rows=[]
    for name in selection:
        d=recipes[name]['n']//2;r0=[x for x in recipes[name]['steps'] if 'cut'in x]
        z=cut_recipe(d,seeds)
        assert all(list(a['cut'])==b['cut'] for a,b in zip(z,r0))
        same=[set(a['pivots'])==set(b['pivots']) for a,b in zip(z,r0)]
        rows.append(dict(name=name,d=d,identical_pivot_sets=same,
                         differing_pivots_by_cut=[len(set(a['pivots'])^set(b['pivots'])) for a,b in zip(z,r0)]))
    return rows


def construct_prefix(d,steps):
    lita=construct.read_lita(ROOT/'.local/ref/lita.py')
    work=construct.square(lita,2*d)
    for s in steps:work,_=work.cut(*s['cut'],s['pivots'])
    return work


def merge_two(work):
    # The pinned 4 cuts involved are invariant under the ordinary vertex
    # symmetry; the two local first/third coincidences are checked by replay.
    raw=dict(reduce=[dict(factor=1,pivot=1,relation=[[1,-1],[13,1]]),
                     dict(factor=1,pivot=7,relation=[[7,-1],[19,1]])],rank=work.rank-2)
    return replay.reduce_group(work,raw)


if __name__=='__main__':
    S,R=get_seed();print(json.dumps({'known':check_known(S,R),'orbit_types_per_cut':[len(s) for s in S]},indent=2),flush=True)
    if len(sys.argv)>1:
        d=int(sys.argv[1]);work=construct_prefix(d,cut_recipe(d,S));print('cut rank',work.rank,flush=True)
        work=merge_two(work);print('after two merges',work.rank,flush=True)
        path=HERE/('x'.join(map(str,work.shape))+f'_m{work.rank}_Q_transported.txt.gz')
        work.write(path);print(path)
