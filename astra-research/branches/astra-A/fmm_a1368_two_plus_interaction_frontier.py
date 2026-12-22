"""Generate all nontrivial start envelopes for two standard plus moves, with rank-safe exact checks."""
from pathlib import Path
import itertools as it,collections as co,gzip,json
import fmm_a1237_portal_native_shears as m
from fmm_a1316_one_plus_marginal_closure_census import bit,extend
from fmm_a1238_portal_parallel_exact_rebase import dependencies

def main():
 H=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))
 PRE=json.loads(Path('FMM-A1359-rank-safe-one-plus-closure-result.json').read_text())
 CIR=json.loads(Path('FMM-A1367-packet-circuits-through-four-result.json').read_text())
 S=m.evaluation(m.A['base']);P=[tuple(X['I'])for X in H['packet_basis']]
 Q=[[[S[i][h]for i in X['bases'][h]]for h in range(3)]for X in H['packet_basis']]
 B=[[[bit(V)for V in W]for W in X]for X in Q];N=len(P)
 stable=[frozenset(I)for I,J in PRE['larger']];cache={};front=co.defaultdict(set)
 pf=lambda I,h:[x for i in I for x in Q[i][h]]
 def rankexact(I,h):return len(dependencies(pf(I,h))[0])
 for I,hs in CIR['quads_union']:front[tuple(I)].add('four-circuit')
 bitspaces=[]
 for h in range(3):
    R=[]
    for i in range(N):
        W={0}
        for z in B[i][h]:W|={z^x for x in W}
        W.discard(0);R.append(W)
    bitspaces.append(R)
 for I in sorted(stable,key=lambda x:(len(x),tuple(sorted(x)))):
    U=[extend({},[x for i in I for x in B[i][h]])for h in range(3)]
    d=tuple(rankexact(I,h)for h in range(3))
    assert tuple(map(len,U))==d
    for j in range(N):
        if j not in I:front[tuple(sorted((*I,j)))].add('attached')
    for h in range(3):
        F=co.defaultdict(set)
        candidates=set()
        for j,W in enumerate(bitspaces[h]):
            if j in I:continue
            for z in W:
                x=z
                # Reduce using recorded pivots in descending order; free leading bits need retaining.
                r=0
                while x:
                    k=x.bit_length()-1
                    if k in U[h]:x^=U[h][k]
                    else:r^=1<<k;x^=1<<k
                if not r:
                    # Even if this is only a mod2 contact, retain all j-pairs for exact testing.
                    candidates.update(tuple(sorted((j,k)))for k in range(N)if k not in I and j!=k)
                else:
                    for k in F[r]:
                        if j!=k:candidates.add(tuple(sorted((j,k))))
                    F[r].add(j)
        for j,k in sorted(candidates):
            R=I|{j,k}
            if rankexact(R,h)<d[h]+len(Q[j][h])+len(Q[k][h]):
                front[tuple(sorted(R))].add('pair-to-closed')
 for I,J in it.combinations(stable,2):
    K=tuple(sorted(I|J))
    if I&J:front[K].add('two-closed-overlap');continue
    for h in range(3):
        if rankexact(K,h)<rankexact(I,h)+rankexact(J,h):
            front[K].add('two-closed-contact');break
 print('number of distinct raw candidate envelopes',len(front),'labels',dict(co.Counter(t for V in front.values()for t in V)),flush=True)
 with Path('FMM-A1368-two-plus-interaction-frontier-result.json').open('x')as file:
    json.dump(dict(raw=[[I,sorted(V)]for I,V in sorted(front.items())],hist=dict(co.Counter(len(I)for I in front))),file)
if __name__=='__main__':main()
