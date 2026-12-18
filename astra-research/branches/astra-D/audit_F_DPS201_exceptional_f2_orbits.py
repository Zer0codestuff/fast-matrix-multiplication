"""Compare new characteristic-zero endpoints under all 192 certified binary ambient symmetries."""
from pathlib import Path
from fractions import Fraction as Q
import json
from audit_F_DPS201_punctured_strassen import rnorm
F=Path('../astra-F/rank48-public')
N='4x4x4_48_201'

def bit(t):
    return sum((int(x)&1)<<i for i,x in enumerate(t))
def key(V):
    T=[]
    for t in V:
        w,P=rnorm(t)
        if w.denominator!=1 or not (w.numerator&1):continue
        X=tuple(sum((v&1)<<i for i,v in p) for p in P)
        if all(X):T.append(X)
    return tuple(sorted(T))
def act(u,cols):
    n=0
    for j in range(8):
        if (u>>j)&1:n^=cols[j]
    return n
def orbit(T,G):
    for g in G:
        yield tuple(sorted(tuple(act(u,x) for u,x in zip(t,g)) for t in T))
def main():
    H=json.load(open('audit_F_DPS201_exceptional_punctures_result.json'))
    U={q['parameter']:q for q in json.load(open('audit_F_DPS201_exceptional_closed_tensors_result.json'))}
    L=json.loads((F/(N+'_residual_rank17_integer_population_verified.json')).read_text())['cells_with_small_Z_points']
    G=[x['induced'] for x in json.load(open(F/(N+'_ambient_residual_symmetry.json')))['ambient_symmetries_and_induced_maps']]
    assert len(G)==192
    P={};O=[]
    for i,_,score,values,S in L:P.setdefault(key(S),[]).append(i)
    seeds=[]
    for x in H:
        val=x['parameter']
        S=[[[Q(v) for v in f] for f in t]
           for t in U[val]['outer_factors']+x['best_found']['local_factors']]
        a=key(S);O0=set(orbit(a,G))
        r=sorted(set(j for o in O0 for j in P.get(o,[])))
        row=dict(parameter=val,active_mod2=len(a),orbit_size=len(O0),matches_against_80=r,
                 prior_new_orbit=[i for i,t in enumerate(seeds) if t in O0])
        print(row,flush=True)
        O.append(row);seeds.append(a)
    Path('audit_F_DPS201_exceptional_f2_orbits_result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
