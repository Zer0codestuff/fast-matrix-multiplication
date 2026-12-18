"""Verify all full anchor ranges, proper normalized similarity, and lift support counts."""
from pathlib import Path
from itertools import product
import json,re
import numpy as np
from audit_F_rank15_offblock_independent import F,N,read,bit,linear,basis,red,span,trans,prod,inv,pack

def main():
    H=read('_ambient_residual_symmetry')['ambient_symmetries_and_induced_maps']
    R=read('_residual_8cube')['residual']
    S=[[sum((R[(i*8+j)*8+k]&1)<<j for j in range(8)) for i in range(8)]for k in range(8)]
    def slice(q):return [linear(q,[M[i] for M in S]) for i in range(8)]
    D={}
    for light,min_d in [(4,4),(7,3)]:
        I=inv(slice(light));P={q:prod(slice(q),I) for q in range(256)}
        S0=[]
        for g in H:
            A,B,C=g['induced']
            G=trans(inv(trans(C,8)),8)  # columns of inverse; verified explicit below
            # dual on functionals: inverse transpose of the column action
            def dual(y,V):
                return sum(bit(y&v)<<i for i,v in enumerate(inv(trans(V,8))))
            def dual0(y,V):return sum(bit(y&v)<<i for i,v in enumerate(trans(inv(trans(V,8)),8)))
            K=trans(C,8);Kinv=inv(K);Cinv=trans(Kinv,8)
            def d(q):return sum(bit(q&v)<<i for i,v in enumerate(Cinv))
            if d(light)!=light:continue
            A0=trans(A,8);Ainv=inv(A0);Adual=trans(Ainv,8)
            for k in range(8):
                r=1<<k
                assert P[d(r)]==prod(prod(A0,P[r]),Ainv)
            # Indexed maps: A acts on a column; dual A^{-T} acts on covector column.
            G0=[linear(a,A) for a in range(256)]
            G1=[sum(bit(b&v)<<k for k,v in enumerate(trans(Ainv,8))) for b in range(256)]
            assert all(bit(a&b)==bit(G0[a]&G1[b]) for a in [1,2,4,8,16,32,64,128] for b in [1,2,4,8,16,32,64,128])
            S0.append((G0,G1))
        assert len(S0)==(48 if light==4 else 4)
        l,n,*reps=map(int,(F/f'residual_rank16_idempotent_anchors_201_{light}.in').read_text().split())
        assert l==light and n==len(reps)
        covered=set()
        L=[]
        for u in reps:
            a,b=u>>8,u&255
            assert a and b
            T={(U[a]<<8)|V[b] for U,V in S0}
            assert u==min(T) and not(T&covered)
            covered|=T;L.append(len(T))
        assert len(covered)==65025
        row=dict(validated_similarity_maps=len(S0),representatives=n,orbit_size_histogram={k:L.count(k) for k in sorted(set(L))},
                 required_d=range(min_d,8),full_verdicts=[])
        for d in row['required_d']:
            q=(F/f'residual_rank16_idempotent_anchor_201_{light}_d{d}.log').read_text().splitlines()
            assert q and re.search(r'dependency '+str(d+1)+r' anchor reps '+str(n),q[0])
            assert re.search(r'EXACT no compatible common-anchor completion anchors \[0,'+str(n)+r'\)',q[-1])
            row['full_verdicts'].append(q[-1])
        row['required_d']=list(row['required_d'])
        D[light]=row
        print(light,row,flush=True)
    Path('audit_F_rank16_anchor_coverage_result.json').write_text(json.dumps(D,indent=2)+'\n')
if __name__=='__main__':main()
