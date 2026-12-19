"""Exact combinatorial d*w band gauge search with quotient pair coincidences."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict, Counter
from fractions import Fraction as F
import gzip,sys,json,time,math
from install_E51_column_aggregate import load,read,norm
from scout_band_hole_rankone import factor
from materialize_band_hole_rankone import basis
HERE=Path(__file__).resolve().parent

def run(name,width):
    t0=time.monotonic();pa=Path(name)
    with gzip.open(pa,'rt')as f:S,r=load(f);U=tuple(read(l)for l in f)
    d=S[0]//2;assert S==(2*d,2*d,2*d+1) and 1<=width<=2*d
    A=json.loads(pa.with_name(pa.name.removesuffix('.txt.gz')+'-tags.json').read_text())
    K=defaultdict(list);long=((2*d,1),);by=defaultdict(list)
    for i,(tag,ij,slot)in enumerate(A):
        C=U[i][1][2]
        if all(j//(2*d)==2*d for j,w in C):
            c,u=factor(C,2*d);assert c==long
            by[u].append(i)
        if tag!='column' or not ((slot==1 and ij[0]<d)or(slot==4 and ij[0]>0)):continue
        X,Y=factor(C,2*d);assert X==long;K[Y].append(i)
    V=tuple(sorted(K,key=lambda q:(len(q),q)));assert dict(K)==dict(by) and len(V)==2*d and all(len(W)==d for W in K.values())
    R,Rinv,det=basis(2*d,list(range(2*d)),V);assert abs(det)==1
    H=[];G=[defaultdict(list),defaultdict(list)];basis_killed={i:k for k,v in enumerate(V)for i in K[v]}
    for i,(w,W) in enumerate(U):
        if i in basis_killed:
            H.append(None);continue
        M=2*d
        C=tuple((j,v)for j,v in W[2]if j//M!=M)
        Cpart,mu=norm(C);Z={j%M:v for j,v in W[2]if j//M==M}
        H.append(tuple(sum(x*Z.get(j,0)for j,x in enumerate(Y))/mu for Y in Rinv))
        for mode in (0,1):G[mode][(norm(W[mode])[0],Cpart)].append(i)
    E=defaultdict(list)
    for mode in (0,1):
        for J in G[mode].values():
            for i,j in combinations(J,2):
                req=sum(1<<k for k,(u,v)in enumerate(zip(H[i],H[j],strict=True))if u!=v)
                if req.bit_count()<=width:E[req].append((i,j,mode))
    T=list(E.items());best=(0,0,(),[]);nonzero_peaks=0
    for Q in combinations(range(2*d),width):
        q=sum(1<<j for j in Q);Z=[(i,j,m)for h,Y in T if h&q==h for i,j,m in Y]
        used=set();ed=[]
        for i,j,m in sorted(Z):
            if i in used or j in used:continue
            used.update((i,j));ed.append((i,j,m))
        if ed:nonzero_peaks+=1
        if (len(ed),len(Z))>best[:2]:best=(len(ed),len(Z),Q,ed)
    O=dict(shape=S,width=width,d=d,rank=r,selected_subspaces=math.comb(2*d,width),best_disjoint=best[0],proportional_pairs=best[1],best_indices=best[2],best_pairs=best[3],directions=V,matched_pair_constraints=len(E),positive_choices=nonzero_peaks,source=pa.name,source_candidates=[len(v)for v in V],secs=time.monotonic()-t0)
    (HERE/f'B-E35-STRONG-BAND-PAIR-GAUGE-d{d}-w{width}.json').write_text(json.dumps(O,indent=2)+'\n')
    print({k:v if k not in ('directions','best_pairs')else len(v)for k,v in O.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
