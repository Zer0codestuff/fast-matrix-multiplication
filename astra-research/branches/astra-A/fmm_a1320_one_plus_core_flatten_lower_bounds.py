"""Small closure tensors after exact substitution peeling; test first strong rank certificates."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json,math
import fmm_a1237_portal_native_shears as m
from fmm_a1239_portal_laurent_pole_packets import addatom
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def main():
    H=json.loads(Path('FMM-A1319-one-plus-closure-rank-peeling-result.json').read_text())
    S=m.evaluation(m.A['base']);R=[]
    for u,Z in enumerate(H):
        I=sorted(set(it.chain.from_iterable(Z['remaining'])))
        if not I:continue
        X={};n=len(I)
        for i in I:addatom(X,S[i])
        W,d=compact(X);B=max(d);details=[];axes=[]
        C,T=commutator(W,d,n);B=max(B,C)
        if B<n:
            for h in sorted(range(3),key=lambda j:d[j]):
                for k in (1,2,3,4):
                    if k>=d[h]or math.comb(d[h],k)*d[(h+1)%3]>3500:continue
                    r,p=koszul(W,d,h,k);details.append([h,k,r,p])
                    B=max(B,r)
                    if B>=n:break
                if B>=n:break
        row=dict(index=u,old=n,shape=d,indices=I,rank_lower=B,commutator=T,koszul=details,
                 compact_tensor=[[list(k),str(v)]for k,v in sorted(W.items())],
                 tensor=[[list(k),str(v)]for k,v in sorted(X.items())])
        R.append(row)
        print(u,n,d,B,'comm',T,'Koszul',details,flush=True)
    with Path('FMM-A1320-one-plus-core-flattten-bounds.json').open('x')as file:json.dump(R,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
