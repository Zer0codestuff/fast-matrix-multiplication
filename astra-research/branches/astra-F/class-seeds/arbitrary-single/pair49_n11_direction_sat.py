#!/usr/bin/env python3
"""Small exact SAT for permitted ten distinct mode directions."""
from pair49_shrink import *
sys.path.insert(0,str(P))
from residual_sat import CNF
from pysat.solvers import Cadical195
from itertools import permutations

def main():
    F=json.loads((H/'pair49_deep_n11_substitution_koszul.json').read_text())
    U=json.loads((H/'pair49_deep_n11_subspace_cuts.json').read_text())
    assert F['type']==U['type']
    N=CNF();X=[{u:N.new() for u in row['bad_directions']} for row in F['modes']]
    stats=Counter()
    for m in range(3):
        V=list(X[m].values());N.add(N.tally(V,10));N.add(N.NEG(N.tally(V,11)))
        for mask,c in U['modes'][m]['constraints']:
            W=[X[m][u] for u in bits(mask)]
            if c>=len(W):continue
            N.add(N.NEG(N.tally(W,c+1)));stats['subspace']+=1
    E=defaultdict(set)
    for a,b,u,v in F['forced_coincidence']:
        x,y=X[a][u],X[b][v]
        E[a,x,b].add(y);E[b,y,a].add(x)
    for (a,x,b),L in E.items():
        for u,v in combinations(L,2):
            N.add(-x,-u,-v);stats['two_neighbors_one_mode']+=1
    oriented=set()
    for a,b,c in permutations(range(3)):
      for x in X[a].values():
       for y in E.get((a,x,b),()):
        for z in E.get((b,y,c),()):
         for w in E.get((c,z,a),()):
            if x==w:continue
            L=tuple(sorted((x,y,z,w)))
            if L not in oriented:oriented.add(L);N.add(*[-i for i in L])
    stats['forced_component_path']+=len(oriented)
    D=H/'pair49_deep_n11_direction'
    D.with_suffix('.cnf').write_text(f'p cnf {N.n} {len(N.clauses)}'+chr(10)+chr(10).join(' '.join(map(str,c+[0])) for c in N.clauses)+chr(10))
    print(N.n,len(N.clauses),dict(stats),flush=True)
    s=Cadical195(bootstrap_with=N.clauses,with_proof=True);ans=s.solve()
    if not ans:
        D.with_suffix('.drat').write_text(chr(10).join(s.get_proof())+chr(10))
    else:
        sol={x for x in s.get_model() if x>0}
        V=[sorted(u for u,i in M.items() if i in sol) for M in X]
        assert all(len(t)==10 for t in V)
        D.with_suffix('.candidate_labels.json').write_text(json.dumps(V,separators=(',',':'))+chr(10))
    print('SAT',ans,flush=True)
if __name__=='__main__':main()
