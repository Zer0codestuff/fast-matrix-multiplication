"""One independent marginal suffices to remove a stock product using substitution and quotient."""
from pathlib import Path
import itertools as it,json,gzip,collections as co
from fmm_a1237_portal_native_shears import evaluation,A as chart
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1446_disjoint_flip_rankone_updates import read
def remove(S,J):
    P=[]
    while J:
        K0={}
        for h in range(3):
            _,K=dependencies([S[i][h]for i in J]);Q={i for u in K for i in u}
            for k,i in enumerate(J):
                if k not in Q:K0.setdefault(i,[]).append(h)
        if not K0:break
        i=min(K0,key=lambda i:(-len(K0[i]),i));P.append((i,K0[i]));J.remove(i)
    return J,P
def main():
 S=evaluation(chart['base']);P=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))['packet_basis']
 for h in range(3):
    from fmm_a1446_disjoint_flip_rankone_updates import pair
    assert len(dependencies([pair(F,h)for F in S])[0])==len(S)
 H=json.loads(Path('FMM-A1369-fast-two-plus-frontier-cores-result.json').read_text())
 W=json.loads(Path('FMM-A1431-physical-thirteen-packet-cores-result.json').read_text())
 R=[]
 for u in H['cores']:
    J=u['remaining'];j,k=remove(S,J.copy())
    R.append(dict(kind='static',sequence=J,core=j,removed=k))
 T=[dict(origin=u['origin'],label=u['packet_count'])for u in W]
 for n in (16,17,23,24,25):
    q=f'FMM-A1440-external-operand-coverage-{n}.json'if n>=23 else f'FMM-A1436-targeted-third-plus-coverage-{n}.json'
    h,K=read(q); T.append(dict(origin=sorted({i for j in h['packets']for i in P[j]['I']}),label=n))
 for u in T:
    J=u['origin'];j,k=remove(S,J.copy());X,d=compact(tensor([S[i]for i in j]));r,_=commutator(X,d,len(j))
    print(u['label'],len(J),'->',len(j),d,'comm',r,'can peel',k,flush=True)
    R.append(dict(kind='physical',n=u['label'],sequence=J,core=j,removed=k,d=d,comm=r))
 assert all(len(u['core'])+len(u['removed'])==len(u['sequence'])for u in R)
 with Path('FMM-A1449-one-margin-coloop-elimination-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
