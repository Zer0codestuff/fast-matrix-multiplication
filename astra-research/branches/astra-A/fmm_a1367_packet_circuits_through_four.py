"""Enumerate every possible rational packet dependency on at most four original packets."""
import itertools as it,json,gzip,collections as co
from pathlib import Path
import fmm_a1237_portal_native_shears as m
from fmm_a1316_one_plus_marginal_closure_census import bit,extend
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def main():
 H=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))
 S=m.evaluation(m.A['base']);P=[tuple(X['I'])for X in H['packet_basis']]
 Q=[[[S[i][h]for i in X['bases'][h]]for h in range(3)]for X in H['packet_basis']]
 N=len(P);A=[];R=co.defaultdict(list)
 for h in range(3):
    L={}
    for i,W in enumerate(Q):
        B=[bit(v)for v in W[h]]; C={0}
        for v in B:C|={v^u for u in C}
        assert len(C)==1<<len(B);C.remove(0)
        for v in C:
            assert v not in L;L[v]=i
    D=co.defaultdict(set);T=set();F=set()
    for (x,i),(y,j)in it.combinations(L.items(),2):
        if i==j:continue
        z=x^y
        if z in L:
            k=L[z];assert k not in [i,j]
            T.add(tuple(sorted((i,j,k))))
        u=tuple(sorted((i,j)))
        for v in D[z]:
            if len(set(u+v))==4:F.add(tuple(sorted(u+v)))
        D[z].add(u)
    V=set(F)
    for I in T:
        for i in range(N):
            if i not in I:V.add(tuple(sorted((*I,i))))
    F0=[]
    def rankdrop(I):
        Z=[z for i in I for z in Q[i][h]]
        return len(Z)-len(dependencies(Z)[0])
    Tr={I for I in T if rankdrop(I)}
    for I in sorted(V):
        if any(J in Tr for J in it.combinations(I,3)):continue
        d=rankdrop(I)
        if d:F0.append((I,d));R[I].append(h)
    print(h,'lines',len(L),'triple mod2/exact',len(T),len(Tr),'four mod2/exact minimal',len(V),len(F0),flush=True)
    A.append(dict(mode=h,triples=sorted(Tr),quads=F0))
 with Path('FMM-A1367-packet-circuits-through-four-result.json').open('x')as file:
    json.dump(dict(axes=A,quads_union=[[i,h]for i,h in sorted(R.items())]),file)
if __name__=='__main__':main()
