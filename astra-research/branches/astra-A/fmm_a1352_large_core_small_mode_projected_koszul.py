"""Small six-mode direction census for the three remaining one-plus packets."""
from pathlib import Path
import collections as co,math,json
from fractions import Fraction as Q
from fmm_a1337_width12_residual_atom_admissible_binary import projection,binary_koszul
from fmm_a1241_u5_one_external_direction import bitrank
def main():
 H=json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text());R=[]
 for A in [r for r in H if r['index']in (3,12,18)]:
    d=A['shape'];h=d.index(6); X={tuple(t)for t,c in A['compact_tensor']if Q(c).numerator%2}
    N=A['old']-2;e=list(d);e[h]-=1
    seq=[(b,p)for b in range(3)for p in range(1,min(5,e[b]-1)) if math.comb(e[b],p)*e[(b+1)%3]<=1800]
    seq.sort(key=lambda t: -binary_koszul(X,d,*t)/(math.comb(d[t[0]]-1,t[1])))
    best={};allowed=[];count=co.Counter();lb=co.Counter()
    for x in range(1,1<<d[h]):
        Y=projection(X,d,h,x)
        bound=0
        for b,p in seq:
            r=binary_koszul(Y,e,b,p);n=math.comb(e[b]-1,p);bound=max(bound,(r+n-1)//n)
            if r>N*n:
                count[str((b,p))]+=1;best[str(x)]=[b,p,r];break
        else:allowed.append(x)
        lb[bound]+=1
    print(A['index'],h,N,'allowed',len(allowed), 'span',len(bitrank(allowed)),'bounds',lb,flush=True)
    R.append(dict(index=A['index'],h=h,n=N,allowed=allowed,span=len(bitrank(allowed)),rejections=count,certificates=best,lb=lb))
 with Path('FMM-A1352-large-core-small-mode-projected-koszul-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
