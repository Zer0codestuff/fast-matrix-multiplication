"""Small bounded connected two-plus precursor: attach one packet to each nontrivial first closure."""
from pathlib import Path
import itertools as it,collections as co,gzip,json
import fmm_a1237_portal_native_shears as m
from fmm_a1316_one_plus_marginal_closure_census import bit,extend
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1319_one_plus_closure_rank_peeling import close

def main():
 H=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))
 PRE=json.loads(Path('FMM-A1359-rank-safe-one-plus-closure-result.json').read_text())
 S=m.evaluation(m.A['base']);P=[tuple(X['I'])for X in H['packet_basis']]
 Q=[[[S[i][h]for i in X['bases'][h]]for h in range(3)]for X in H['packet_basis']]
 B=[[[bit(V)for V in W]for W in X]for X in Q];N=len(P);cache={}
 def get(I):
    I=tuple(sorted(I))
    if I not in cache:
        R=[extend({},[x for a in I for x in B[a][h]])for h in range(3)]
        d=tuple(len(dependencies([x for a in I for x in Q[a][h]])[0])for h in range(3))
        cache[I]=R,d
    return cache[I]
 L={tuple(I)for I,J in PRE['larger']};C=co.defaultdict(list);K=co.Counter();notes={}
 for I in sorted(L,key=lambda I:(len(I),I)):
    for j in range(N):
        if j in I:continue
        X=set(I)|{j};chain=[]
        while True:
            l=len(X)
            for k in range(N):
                if k in X:continue
                R,d=get(X)
                for h in range(3):
                    s0=d[h]+len(Q[k][h]);V=extend(R[h],B[k][h])
                    if len(V)==s0:continue
                    Z=[x for a in X for x in Q[a][h]]+Q[k][h]
                    if len(dependencies(Z)[0])<s0:X.add(k);chain.append([k,h]);break
            if len(X)==l:break
        Y=tuple(sorted(X));C[Y].append([I,j,chain]);K[len(Y)]+=1
    if len(notes)<6:notes[I]=len(C)
 print('closures',len(C),'hist',dict(K),'states',len(cache),'nontrivial',len(L),flush=True)
 M=co.defaultdict(list);Bound=[]
 for I,J in sorted(C.items(),key=lambda z:(sum(len(P[i])for i in z[0]),z[0])):
    A,U=close(S,[P[i]for i in I])
    X=tuple(sorted(it.chain.from_iterable(U)))
    M[X].append(I)
    if len(M[X])==1:Bound.append(dict(closure=I,peel=A,remaining=X))
 print('distinct cores',len(M),'sizes',dict(co.Counter(map(len,M))),'nonempty',sum(bool(x)for x in M),flush=True)
 with Path('FMM-A1365-connected-two-plus-pilot-result.json').open('x')as file:
    json.dump(dict(closures=[[I,len(J),J[0]]for I,J in C.items()],hist=dict(K),cores=Bound),file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
