"""Exact small Hopcroft–Kerr stencil composed with clipped even/odd LITA leaves."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product,accumulate
from math import gcd
import gzip,sys,json,time,hashlib
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from five_cut_transport import ROOT
from E48_outer_flag_gauges import read
from F04_materialize_grouped_outer import put,from_file

def run(D):
    t0=time.monotonic();f='constructed/section3/2x3x3-r15-hk71-d169dc7.json'
    A=next(W for W in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if W.get('file')==f);Q=tuple(A['format'])
    T=[tuple(tuple((i//Q[(a+1)%3],i%Q[(a+1)%3],F(str(v)))for i,v in enumerate(list(V))if v)for a,V in enumerate(O))for O in read(Q,A)]
    B=defaultdict(F)
    for W in T:
        for ((i,j,x),(jj,k,y),(kk,ii,z))in product(*W):B[i,j,jj,k,kk,ii]+=x*y*z
    ref={(i,j,j,k,k,i):1 for i,j,k in product(*map(range,Q))};assert {k:v for k,v in B.items()if v}==ref
    W=((14,14), (14,14,14)if D[1]==42 else (15,15,15), (15,15,14) if D[2]==44 else (15,15,15))
    assert tuple(map(sum,W))==D
    O=[list(accumulate((0,*U)))for U in W]
    ex=[tuple(min(max(W[j][i]for i,k,w in A[j]),max(W[j][k]for i,k,w in A[(j+2)%3]))for j in range(3))for A in T]
    paths={(14,14,14):E/'14x14x14_m1586_Q_even_F04-inner-LITA.txt.gz',(14,14,15):HERE/'14x14x15_m1709_Q_odd_LITA_successive_defect_fill.txt.gz',(14,15,15):HERE/'14x15x15_m1836_Q_odd_LITA_successive_defect_fill.txt.gz'}
    N={(14,14,14):1586,(14,14,15):1709,(14,15,15):1836}
    inventory=Counter(ex);n=sum(N[d]*cnt for d,cnt in inventory.items())
    assert n=={(28,42,44):25143,(28,42,45):25635,(28,45,45):27540}[D]
    P={};cert=[]
    def rows():
        for i,(A,H)in enumerate(zip(T,ex,strict=True)):
            if H not in P:
                h,leaf=from_file(paths[H],H);assert h==H and len(leaf)==N[H];P[H]=leaf
            T0=[]
            for leg in range(3):
                k=(leg+1)%3;Z=[]
                for x,y in product(range(H[leg]),range(H[k])):
                    Z.append(tuple(((O[leg][u]+x)*D[k]+O[k][v]+y,z)for u,v,z in A[leg]if x<W[leg][u] and y<W[k][v]))
                T0.append(Z)
            seen=0
            for w,G in P[H]:
                V=[]
                for ax,R in enumerate(G):
                    B0=defaultdict(F)
                    for x,z in R:
                        for i,c in T0[ax][x]:B0[i]+=c*z
                    Z=tuple((u,x)for u,x in sorted(B0.items())if x)
                    if not Z:break
                    g=gcd(*(int(x)for u,x in Z));assert all(x.denominator==1 for u,x in Z);w*=g;V.append(tuple((u,int(x)//g)for u,x in Z))
                if len(V)==3:seen+=1;yield w,V
            assert seen==N[H],(i,H,seen,N[H])
    out=HERE/('x'.join(map(str,D))+f'_m{n}_Q_B-HK-E35-leaf.txt.gz');tmp=out.with_suffix('.gz.part');sha=put(tmp,D,n,rows());tmp.replace(out)
    P0=[dict(shape=S,count=r,leaf=paths[S].name,sha256=hashlib.sha256(gzip.open(paths[S],'rb').read()).hexdigest())for S,r in inventory.items()]
    doc=dict(shape=D,rank=n,source=f,outer_exact_entries=(Q[0]*Q[1]*Q[2])**2,widths=W,inner_leaves=P0,local_shapes=ex,archive=out.name,sha256_uncompressed=sha,seconds=time.monotonic()-t0)
    (HERE/(out.name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(doc,indent=2)+'\n');print({k:v for k,v in doc.items()if k!='local_shapes'},flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1:])))
