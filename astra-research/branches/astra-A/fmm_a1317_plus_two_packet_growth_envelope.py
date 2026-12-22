"""One-plus marginal closure for every starting pair; exact rank checks only on possible contacts."""
from pathlib import Path
import itertools as it,collections as co,gzip,json
import fmm_a1237_portal_native_shears as m
from fmm_a1316_one_plus_marginal_closure_census import bit,extend
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def main():
    H=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))
    S=m.evaluation(m.A['base']);P=[tuple(X['I'])for X in H['packet_basis']]
    Q0=[[[S[i][h]for i in X['bases'][h]]for h in range(3)]for X in H['packet_basis']]
    B=[[[bit(V)for V in W]for W in X]for X in Q0]
    N=len(P);A=co.Counter();G=co.defaultdict(list);missing=co.Counter()
    for i,j in it.combinations(range(N),2):
        Q1=[extend({},B[i][h]+B[j][h])for h in range(3)]
        I={i,j};chain=[]
        while True:
            l=len(I)
            for k in range(N):
                if k in I:continue
                for h in range(3):
                    V=extend(Q1[h],B[k][h])
                    if len(V)<len(Q1[h])+len(B[k][h]):
                        # Upper bound in characteristic 2; only accepted as rational if exact.
                        U=[U0 for a in I for U0 in Q0[a][h]];d0=len(dependencies(U)[0]);d1=len(dependencies(U+Q0[k][h])[0])
                        if d1<d0+len(Q0[k][h]):
                            I.add(k);chain.append((k,h));Q1=[extend(Q1[h],B[k][h])for h in range(3)];break
                        missing['mod_only']+=1
            if len(I)==l:break
        q=sum(len(P[a])for a in I);A[len(I),q]+=1
        if len(I)>2:G[tuple(sorted(I))].append([i,j,chain])
    print('closure sizes',dict(A),'distinct nontrivial',len(G),'missing',dict(missing),flush=True)
    for I,U in sorted(G.items(),key=lambda z:(sum(len(P[i])for i in z[0]),len(z[0])),reverse=True)[:12]:
        print('max',len(I),sum(len(P[i])for i in I),[P[i]for i in I],len(U),flush=True)
    with Path('FMM-A1317-plus-one-packet-growth-envelope-result.json').open('x')as file:
        json.dump(dict(packet=P,hist=[[k,v]for k,v in sorted(A.items())],larger=[[k,v]for k,v in G.items()],missing=dict(missing)),file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
