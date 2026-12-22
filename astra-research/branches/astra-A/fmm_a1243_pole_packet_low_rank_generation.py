"""Verify direct rank-generation lower bound for u5; screen u9 before committing."""
from pathlib import Path
import collections as co,itertools as it,json
from fractions import Fraction as Q
import sympy as sp
from fmm_a1240_pole_packet_ranks import compact,Z
from fmm_a1241_u5_one_external_direction import bitrank
def F(samples,shape,h):
    a,b=(h+1)%3,(h+2)%3;n=shape[b];m=shape[a]
    S=[sum((int(c)%2)<<(n*t[a]+t[b])for t,c in samples.items()if t[h]==i)for i in range(shape[h])]
    assert len(bitrank(S))==shape[h]
    # Enumerate binary slice space in a Gray walk.
    v=0; base=co.defaultdict(list); hist=co.Counter()
    for i in range(1,1<<shape[h]):
        v^=S[(i&-i).bit_length()-1];x=i^(i>>1)
        r=len(bitrank((v>>(n*j))&((1<<n)-1)for j in range(m)))
        base[r].append(x);hist[r]+=1
    return dict(binary_hist=hist, rank_generation_span=[len(bitrank([v for h,L in base.items()if h<=i for v in L]))for i in range(1,min(n,m)+1)])
def main():
    H=[]
    for label,groups in json.loads(Z.read_text())['axes']:
        for g in groups:
            n=len(g['indices'])
            if max(g['shape_bound'])>=n or n>20:continue
            W={tuple(A[:3]):Q(A[-1])for A in g['exact_t']}
            X,d=compact(W); R0=dict(label=label,shape=d,indices=g['indices'],modes=[F(X,d,h)for h in range(3)])
            if label=='u5^1':
                x=sp.symbols('x:9');A=sp.zeros(d[1],d[2])
                for (i,j,k),c in X.items():A[j,k]+=c*x[i]
                r1=A.extract((1,2,4),(5,6,7)).det().expand()
                r2=A.extract((2,3,4),(5,6,7)).det().expand()
                assert {r1,r2}=={-x[5]**2*x[8],-x[5]**3-x[5]**2*x[8]} or sp.expand(r1+r2) in (x[5]**3,-x[5]**3) or sp.expand(r1-r2) in (x[5]**3,-x[5]**3)
                assert len(bitrank([sum((int(c)%2)<<(8*j+k)for (a,j,k),c in X.items()if a==i)for i in range(9)]))==9
                R0.update(rational_rank_lower=11,minor1=str(r1),minor2=str(r2))
            H.append(R0);print(R0,flush=True)
    with Path('FMM-A1243-pole-packet-low-rank-generation-result.json').open('x')as file:json.dump(H,file,indent=2);file.write('\n')
if __name__=='__main__':main()
