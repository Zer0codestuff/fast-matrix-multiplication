"""Audit all static marginal closure starts with rank-safe characteristic-two pruning."""
from pathlib import Path
import itertools as it,collections as co,gzip,json
import fmm_a1237_portal_native_shears as m
from fmm_a1316_one_plus_marginal_closure_census import bit,extend
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def main():
 H=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))
 PRE=json.loads(Path('FMM-A1317-plus-one-packet-growth-envelope-result.json').read_text())
 S=m.evaluation(m.A['base']);P=[tuple(X['I'])for X in H['packet_basis']]
 Q=[[[S[i][h]for i in X['bases'][h]]for h in range(3)]for X in H['packet_basis']]
 B=[[[bit(V)for V in W]for W in X]for X in Q];N=len(P)
 def state(I):
    I=tuple(sorted(I));R=[extend({},[x for a in I for x in B[a][h]])for h in range(3)]
    d=tuple(len(dependencies([x for a in I for x in Q[a][h]])[0])for h in range(3))
    return R,d
 C={};HIT=co.Counter();G=co.defaultdict(list);K=co.Counter()
 def get(I):
    I0=tuple(sorted(I))
    if I0 not in C:
        C[I0]=state(I0)
        if tuple(map(len,C[I0][0]))!=C[I0][1]:HIT[len(I0)]+=1
    return C[I0]
 for i,j in it.combinations(range(N),2):
    I={i,j};chain=[]
    while True:
        old=len(I)
        for k in range(N):
            if k in I:continue
            R,d=get(I)
            for h in range(3):
                V=extend(R[h],B[k][h]); size=d[h]+len(Q[k][h])
                if len(V)==size:continue
                if len(V)==len(R[h])+len(B[k][h]) and len(R[h])==d[h]:
                    assert False
                W=[x for a in I for x in Q[a][h]]+Q[k][h]
                rank=len(dependencies(W)[0])
                if rank<size:
                    I.add(k);chain.append([k,h]);break
        if len(I)==old:break
    K[len(I),sum(len(P[i0])for i0 in I)]+=1
    if len(I)>2:G[tuple(sorted(I))].append([i,j,chain])
 print('states',len(C),'mod rank drops',dict(HIT),'distinct',len(G),'same closures',G=={tuple(I):J for I,J in PRE['larger']},flush=True)
 with Path('FMM-A1359-rank-safe-one-plus-closure-result.json').open('x')as file:
    json.dump(dict(rank_safe=True,states=len(C),drops=dict(HIT),hist=[[list(i),j]for i,j in sorted(K.items())],larger=[[list(i),j]for i,j in G.items()],same=G=={tuple(I):J for I,J in PRE['larger']}),file)
if __name__=='__main__':main()
