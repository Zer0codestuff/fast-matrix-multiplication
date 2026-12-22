"""Fast mod-2 static envelope pilot; rank-lowering witnesses would be exact, negatives are scoped."""
from pathlib import Path
import itertools as it,collections as co,gzip,json
import fmm_a1237_portal_native_shears as m
from fmm_a1316_one_plus_marginal_closure_census import bit,extend
from fmm_a1319_one_plus_closure_rank_peeling import close
def main():
 H=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))
 PRE=json.loads(Path('FMM-A1368-two-plus-interaction-frontier-result.json').read_text())
 S=m.evaluation(m.A['base']);P=[tuple(X['I'])for X in H['packet_basis']]
 N=len(P);A=[[[bit(S[i][h])for i in X['bases'][h]]for h in range(3)]for X in H['packet_basis']]
 G={};M=co.defaultdict(list);K=co.Counter()
 def get(I):
    if I not in G:
        G[I]=[extend({},[x for i in I for x in A[i][h]])for h in range(3)]
    return G[I]
 W={}
 for I,V in sorted(PRE['raw'],key=lambda x: -len(x[0])):
    Q=tuple(I);J=set(I);walk=[];seen=set()
    while Q not in W:
        walk.append(Q)
        R=get(Q)
        for k in range(N):
            if k in J:continue
            if any(len(extend(R[h],A[k][h]))<len(R[h])+len(A[k][h])for h in range(3)):
                J.add(k)
        if len(J)==len(Q):
            W[Q]=Q;break
        else:Q=tuple(sorted(J))
    C=W[Q]
    for Q0 in walk:W[Q0]=C
    M[C].append([I,V]);K[len(C)]+=1
 print('distinct',len(M),'raw hist',dict(K),'cached',len(G),flush=True)
 Bound=[];seen=set()
 for I in sorted(M,key=lambda I:(sum(len(P[i])for i in I),I)):
    A0,U=close(S,[P[i]for i in I])
    X=tuple(sorted(it.chain.from_iterable(U)))
    if X in seen:continue
    seen.add(X);Bound.append(dict(closure=I,peel=A0,remaining=X))
 print('distinct cores',len(seen),'sizes',dict(co.Counter(map(len,seen))),flush=True)
 with Path('FMM-A1369-fast-two-plus-frontier-cores-result.json').open('x')as file:
    json.dump(dict(closures=[[I,len(J),J[0]]for I,J in M.items()],hist=dict(K),cores=Bound),file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
