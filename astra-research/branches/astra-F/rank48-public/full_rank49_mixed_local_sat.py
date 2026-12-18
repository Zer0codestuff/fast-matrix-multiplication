#!/usr/bin/env python3
"""SAT and independent proof generation for mixed substitutions in exact integer rank49."""
from residual_local_subset_sat import *
def main(path,maxs,budget,kcap):
    J=json.loads(path.read_text());X=[[sum((a%2)<<i for i,a in enumerate(f)) for f in t] for t in J['factors']]
    R=json.loads((D/'full_rank49_mixed_local_surgery_supto9.json').read_text())
    F=sorted([p for p in R['unclosed'] if len(p[0])<=maxs],key=lambda q:(len(q[0]),sum(q[2]),q[0]))[:kcap]
    print('planning',len(F),'SAT cases up to size',maxs,flush=True)
    for S,lb,ds in F:
        r,st,t,M,P=test(X,S,budget);print('subset',S,ds,'result',r,'conflicts',st['conflicts'],'sec',round(t,3),flush=True)
        if M:
            X0=[a for i,a in enumerate(X) if i not in S]+M
            print('VERIFIED FULL F2 rank48 from local replacement',S,X0,flush=True)
            out={'rank':48,'masks':X0,'local_subset':S,'source_file':path.name}
            (D/'full_rank49_mixed_binary_rank48_verified_local.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
            return
        if P:
            pref=(D/'proofs'/('full_rank49_mixed_local_sat_'+'_'.join(map(str,S))))
            with gzip.open(str(pref)+'.cnf.gz','wt') as f:f.write(P[0])
            with gzip.open(str(pref)+'.drat.gz','wt') as f:f.write(P[1])
if __name__=='__main__':main(Path(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
