"""Finite two-axis Laurent corner search; prioritizes manageable packets and direct pair collisions."""
from pathlib import Path
import collections as co,itertools as it,json,sys
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1239_portal_laurent_pole_packets import lseries,pluck
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def specs():
    base=[(Q(1),0)for _ in range(12)]
    U=[j for j in range(12)if j!=6]
    for i,j in it.combinations(U,2):
        for a,b in it.product((-1,1),repeat=2):
            X=base.copy();X[i]=(Q(1),a);X[j]=(Q(1),b)
            yield (X,(0,Q(0),0),f'u{i}:{a},u{j}:{b}')
    for i in U:
        for a,b in it.product((-1,1),(-1,0,1)):
            X=base.copy();X[i]=(Q(1),a)
            yield (X,(b,Q(1),-1 if not b else 1),f'u{i}:{a},s6:{"inf"if not b else b}')
def main():
    H=[];C=co.Counter();G0={};L0=[]
    for i,(X,c,k) in enumerate(specs()):
        E=lseries(X,c,emin=-19,emax=11)
        assert all(max(-sum(min(U)for j,U in enumerate(F)if j!=h)for h in range(3))<=11 for F in E)
        G=pluck(E)
        stable=[(j,[A[min(A)]for A in F])for j,F in enumerate(E)if not sum(map(min,F))]
        U=[F for j,F in stable]
        ranks=[m.rankmod(m.paired(U,h),m.P)for h in range(3)]
        rr=len(U)-min(ranks)
        if rr:
            C['stable_paired_rank_drop_screen']+=1
            r2=[len(dependencies(m.paired(U,h))[0])for h in range(3)]
            if min(r2)<len(U):
                C['stable_paired_rank_drop_exact']+=1
                L0.append(dict(label=k,stable_indices=[j for j,F in stable],ranks=r2))
        D=[]
        for W in G:
            q=set(W['indices']); b=max(W['shape_bound'])
            assert len(q)+len(stable)<=153
            meta={t:v for t,v in W.items()if t!='exact_t'}
            D.append(meta)
            if b<len(q)<27:
                key=json.dumps(W['exact_t'],separators=(',',':'))
                G0.setdefault(key,[W,[]])[1].append(k)
        H.append(dict(label=k,stable=len(U),stable_pair_ranks=ranks,groups=D))
        if i%24==23:print('cases',i+1,'unique small open packet tensors',len(G0),'paired drops',C,flush=True)
    F=list(G0.values())
    F.sort(key=lambda t:(len(t[0]['indices']),-len(t[0]['indices'])+max(t[0]['shape_bound']),-len(t[1])))
    out=dict(cases=H,unique_small_candidates=F,stable_pair_drops=L0)
    with Path('FMM-A1244-portal-double-boundary-pole-corners.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
    print('done',len(H),len(F),len(L0),[(len(A['indices']),A['shape_bound'],B[:2])for A,B in F[:15]],flush=True)
if __name__=='__main__':main()
