"""Audit stability of all final mod-2 local envelopes over Q; no exact closure inference through a rank drop."""
from pathlib import Path
import itertools as it,json,collections as co,gzip,time
import fmm_a1237_portal_native_shears as m
from fmm_a1316_one_plus_marginal_closure_census import bit,extend
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1319_one_plus_closure_rank_peeling import close
def main():
 P=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))['packet_basis']
 S=m.evaluation(m.A['base']);I0=[tuple(W['I'])for W in P];N=len(P)
 Q=[[[S[i][h]for i in W['bases'][h]]for h in range(3)]for W in P]
 B=[[[bit(z)for z in U]for U in W]for W in Q]
 H=json.loads(Path('FMM-A1369-fast-two-plus-frontier-cores-result.json').read_text())
 C=co.Counter();D=[];St=co.Counter();t0=time.monotonic()
 for E,count,src in H['closures']:
    if len(E)==N:
        C['global']+=1
        continue
    E=set(E);changed=False;path=[];was=set(E)
    while True:
        none=True
        for h in range(3):
            X=[z for i in E for z in Q[i][h]];V=extend({},[z for i in E for z in B[i][h]])
            m0=len(V)
            if m0==len(X):rank0=m0
            else:rank0=len(dependencies(X)[0])
            if rank0==m0 and not changed:
                # The input already is a stable modular closure.
                continue
            St['exact_orientation_after_possible_rank_drop']+=1
            for k in range(N):
                if k in E:continue
                Y=extend(V,B[k][h]);d0=rank0+len(Q[k][h])
                if len(Y)>=d0:continue
                rank1=len(dependencies(X+Q[k][h])[0])
                if rank1<d0:
                    E.add(k);none=False;changed=True;path.append([k,h]);break
            if not none:break
        if none:break
    C['corrected'if changed else 'local_stable']+=1
    if changed:
        F,G=close(S,[I0[k]for k in sorted(E)])
        U=sorted(it.chain.from_iterable(G))
        D.append(dict(old=sorted(was),new=sorted(E),path=path,core=U))
    if sum(C.values())%1000==0:print('at',sum(C.values()),C,round(time.monotonic()-t0,1),flush=True)
 print('final',C,'exact exceptional',St,flush=True)
 with Path('FMM-A1438-certified-final-two-plus-envelopes-result.json').open('x')as file:json.dump(dict(tally=C,settings=St,corrected=D),file,indent=2)
if __name__=='__main__':main()
