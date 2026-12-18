"""Universal one-marker affine lifting of the 15-gate ordinary triangle template."""
from collections import defaultdict,deque
from itertools import combinations
from pathlib import Path
import json,random
from fractions import Fraction as F
from e12_circuit import TREE

def lift(terms,root,coords,anchor,targets):
    """coords marks the arcs on which this coefficient uses no off-arc name."""
    G=defaultdict(list);nodes={root}
    for a,b,h,s in terms:
        nodes|={a,b}
        if coords[h]:continue
        G[a].append((b,s));G[b].append((a,s))
    V={};K={**targets, root:F(0)};history=[]
    for z in sorted(nodes):
        if z in V:continue
        D={z:1};W=[z]
        for a in W:
            for b,s in G[a]:
                if b not in D:D[b]=s*D[a];W.append(b)
                else:assert D[b]==s*D[a]
        matches=[(u,D[u]*K[u]) for u in W if u in K]
        if len(set(q for _,q in matches))>1:return None,matches
        h=matches[0][1] if matches else F(0)
        for u in W:V[u]=D[u]*h
        history.append([len(W),sum(u in targets for u in W),int(root in W)])
    assert all(V[u]==w for u,w in K.items())
    E=[V[b]-s*V[a] for a,b,h,s in terms]
    assert all(not q or coords[h] for q,(_,_,h,_) in zip(E,terms))
    return (V,E,history),None

def run():
    T=json.loads(Path('E12-STEINER-ONE-ARC.json').read_text())[0]['targets'];T=list(map(tuple,T));z=(0,0,0)
    # The canonical projective Hamming distance between distinct targets is ≥2.
    dist=min(sum(x!=s*y for x,y in zip(a,b)) for a,b in combinations(T,2) for s in (-1,1))
    assert dist==2
    arcs=[(0,1),(1,2),(2,0)];rng=random.Random(631582);exact=0;spectrum=[]
    for u in range(3):
        C=[u in p for p in arcs]
        for _ in range(11):
            H={q:F(rng.randrange(-7,8),rng.randrange(1,7)) for q in T}
            ans,rec=lift(TREE,z,C,u,H);assert rec is None
            V,E,F0=ans;exact+=len(T)+len(TREE)
            assert all(y<=1 and not (y and root) for _,y,root in F0)
        spectrum.append(F0)
    # A two-name pivot need not transfer. Report the exact component constraint for
    # every case: at most one arc now has both names available to its table.
    two=[]
    for ab in combinations(range(3),2):
        Q=[set(p)==set(ab) for p in arcs]
        ans,_=lift(TREE,z,Q,ab,{q:F(0) for q in T})
        two.append(dict(pivot_names=ab,components=ans[-1],universal=all(y<=1 and not (y and root) for _,y,root in ans[-1])))
    D=dict(exact_projective_target_min_distance=dist,exact_rational_test_consequences=exact,
           universally_liftable=dict(fixed=True,one_marker=True),one_marker_components=spectrum,two_marker_profiles=two)
    Path('E12-TEMPLATE-AFFINE-LIFT.json').write_text(json.dumps(D,indent=2)+'\n');print({k:v for k,v in D.items() if k!='one_marker_components'},flush=True)
if __name__=='__main__':run()
