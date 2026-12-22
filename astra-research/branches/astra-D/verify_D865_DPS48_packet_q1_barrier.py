#!/usr/bin/env python3
"""Rank-two pairspan locus and ambient-packet rank-23 q<=1 obstruction."""
from itertools import combinations
from pathlib import Path
import numpy as np
from flint import nmod_mat,fmpz_mat
import hashlib,json
from verify_D864_DPS48_packet_pairspan_rigidity import matroid_union,rank
from verify_D858_fixed_output_dps_tangent import ints
from verify_D823_DPS48_stochastic_rounding_variance import load

def main():
    K=json.loads(Path('verify-D862-DPS48-exact-24-slot-arc.json').read_text())['moving_labels']
    T=[ints(a)[0][K]for a in zip(*load())]
    p=1009;rng=np.random.default_rng(954864);X,Y=T[:2]
    base=[]
    for J in combinations(range(24),3):
        R=[j for j in range(24)if j not in J]
        for trial in range(40):
            rng.shuffle(R);A=R[:11];B=R[11:]
            if rank(X[list(J)+A],p)==14 and rank(Y[list(J)+B],p)==13:
                A=A.copy();break
        else:A,_=matroid_union([X,Y],J,p)
        assert A is not None
        B=sorted(set(R)-set(A))
        assert not set(A)&set(B) and len(A)+len(B)==21
        assert rank(X[list(J)+A],p)==len(A)+3 and rank(Y[list(J)+B],p)==len(B)+3
        base.append([J,A])
    tally={"U_full":0,"only_V_full":0}
    for J in combinations(range(24),4):
        if rank(X[list(J)],p)==4:tally['U_full']+=1
        else:
            assert rank(Y[list(J)],p)==4
            tally['only_V_full']+=1
    assert len(base)==2024 and sum(tally.values())==10626
    doc=dict(packet_24=K,prime=p,rank2_support="at most two native dyads",triples=base,quadruple_rank_tally=tally,
             result='any rank<=23 alternate needs UV quotient dimension at least 2')
    d=json.dumps(doc,indent=2)+'\n';Path('verify-D865-DPS48-packet-q1-barrier.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),len(base),tally,flush=True)
if __name__=='__main__':main()
