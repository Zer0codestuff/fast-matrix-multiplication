"""Dense-in-exterior-degree, sparse-in-entries bitset Koszul replay for last width21."""
from pathlib import Path
import math,itertools as it,collections as co,time,json
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1240_pole_packet_ranks import compact
from fmm_a1245_portal_jet_rank_cleanup import tensor
def k2(X,d,h,p):
    a,b=(h+1)%3,(h+2)%3;n=d[h]
    O=co.defaultdict(list)
    for t,v in X.items():
        v=Q(v);assert v.denominator%2
        if v.numerator%2:O[t[a]].append((t[h],t[b]))
    I={sum(1<<j for j in w):i for i,w in enumerate(it.combinations(range(n),p+1))}
    R={}; target=20*math.comb(n-1,p)
    for t in it.combinations(range(n),p):
        z=sum(1<<j for j in t)
        for q in range(d[a]):
            v=0
            for i,j in O[q]:
                k=1<<i
                if k&z==0: v^=1<<(I[k|z]*d[b]+j)
            while v:
                i=v.bit_length()-1
                if i not in R:R[i]=v;break
                v^=R[i]
            if len(R)>target:return len(R),True
    return len(R),False
def main():
 H=json.loads(Path('FMM-A1435-disjoint-marginal-losses-final-core-result.json').read_text())
 S=m.evaluation(m.A['base']);X,d=compact(tensor([S[i]for i in H['large']]))
 R=[];tt=time.monotonic()
 for p in (4,5,6,3,7,8):
    for h in range(3):
        q,done=k2(X,d,h,p);f=math.comb(d[h]-1,p);r=(q+f-1)//f
        R.append(dict(h=h,p=p,rank=q,div=f,lb=r,truncated=done));print(R[-1],time.monotonic()-tt,flush=True)
        if r>=21:break
    if r>=21 or time.monotonic()-tt>95:break
 with Path('FMM-A1451-high-degree-exact-koszul-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
