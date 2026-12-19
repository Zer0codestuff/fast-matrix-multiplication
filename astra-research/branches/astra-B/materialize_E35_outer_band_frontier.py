"""Non-grouped adaptive outer exact flat composition including verified E35 band leaves."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from itertools import product,accumulate
from math import gcd
import sys,time,json,gzip,hashlib
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F04_materialize_grouped_outer import from_file,put,load,read
from compose_E20_exact_rectangular import permute
from regroup_E35_band_matched import leaves

def run(X):
    start=time.monotonic();L=leaves()
    A=next(s for s in (list(map(int,l.split()))for l in (HERE/'B-E35-OUTER-MASK-BAND-CAP64-o4.rows').read_text().splitlines())if tuple(s[:3])==X)
    _,_,_,prior,expected,i,*V=A;D=tuple(V[:3]);high=V[3:6];nr=V[6]
    repairs={p:(tuple(K),o,h,r)for p,*K,o,h,r in [V[7+i*7:14+i*7]for i in range(nr)]}
    S=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text())[i];Q=tuple(S['shape']);file=S['file']
    J=next(q for q in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if q.get('file')==file)
    T=[tuple(tuple((i//Q[(a+1)%3],i%Q[(a+1)%3],F(str(v)))for i,v in enumerate(list(V))if v)for a,V in enumerate(O))for O in outer_read(Q,J)]
    B=defaultdict(F)
    for O in T:
        for ((i,j,a),(jj,k,b),(kk,ii,c))in product(*O):B[i,j,jj,k,kk,ii]+=a*b*c
    ref0={(i,j,j,k,k,i):1 for i,j,k in product(*map(range,Q))}
    assert {h:v for h,v in B.items()if v}==ref0
    widths=[[(D[i]//Q[i])+((high[i]>>j)&1)for j in range(Q[i])]for i in range(3)]
    assert list(map(sum,widths))==list(D)
    pref=[list(accumulate((0,*U)))for U in widths]
    ex=[tuple(min(max(widths[j][i]for i,k,w in O[j]),max(widths[j][k]for i,k,w in O[(j+2)%3]))for j in range(3))for O in T]
    paths={(16,16,17):E/'16x16x17_m2385_Q_odd_LITA_successive_defect_fill.txt.gz',
           (16,16,16):E/'16x16x16_m2228_Q_even_F07S-inner-LITA.txt.gz',
           (15,16,17):HERE/'15x16x17_m2310_Q_B-pinned-band-leaf.txt.gz',
           (15,16,16):ROOT/'schemes/15x16x16_m2172_Q.txt.gz'}
    band=HERE/'17x16x16_m2377_Q_B-strong-row-band-hole-16-15-1.txt.gz'
    log=json.loads((HERE/(band.name.removesuffix('.txt.gz')+'.verify.log')).read_text());assert log['violations']==0 and log['rank']==2377
    H={}
    def cache(leaf,K,p0=None):
        key=leaf,K,p0
        if key not in H:
            if p0 is None:h,V=from_file(leaf,K)
            else:
                with gzip.open(leaf,'rt')as z:h,m=load(z);V=list(map(read,z))
                assert len(V)==m;h,V=permute((tuple(map(int,h)),V),p0)
            assert h==K
            H[key]=(V,leaf,hashlib.sha256(gzip.open(leaf,'rb').read()).hexdigest())
        return H[key]
    sizes=[]
    def rows():
        for p,(O,K) in enumerate(zip(T,ex,strict=True)):
            Maps=[]
            for leg in range(3):
                k=(leg+1)%3;Z=[]
                for x,y in product(range(K[leg]),range(K[k])):
                    Z.append(tuple(((pref[leg][u]+x)*D[k]+pref[k][v]+y,w)for u,v,w in O[leg]if x<widths[leg][u] and y<widths[k][v]))
                Maps.append(Z)
            hole=None
            if p in repairs:
                K0,o,h,n=repairs[p];assert K0==K and (o,h)==(0,1) and n==2377
                long=K.index(17);leg=(long+2)%3;u=leg;k=long
                e=(K[u]-1)*K[k]+K[k]-1;assert not Maps[leg][e]
                perm=tuple((j-long)%3 for j in range(3))
                V,leaf,sha=cache(band,K,perm)
                assert all(not any(u==e for u,w in G[leg]) for w,G in V)
                hole=dict(leg=leg,index=e)
            else:
                h0=tuple(sorted(K));n=L[h0];V,leaf,sha=cache(paths[h0],K)
            assert len(V)==n
            den=all(w.denominator==1 for A in Maps for B in A for _,w in B)
            assert den;Maps=[[tuple((i,int(x))for i,x in B)for B in A]for A in Maps]
            active=0
            for w,G in V:
                W0=[]
                for ax,H in enumerate(G):
                    B0=defaultdict(int);S=Maps[ax]
                    for u,x in H:
                        for i,y in S[u]:B0[i]+=x*y
                    L0=sorted((u,x)for u,x in B0.items()if x)
                    if not L0:break
                    g=gcd(*(x for u,x in L0));w*=g;W0.append([(u,x//g)for u,x in L0]if g!=1 else L0)
                if len(W0)==3:active+=1;yield w,W0
            assert active==n,(p,K,n,active)
            sizes.append(dict(id=p,shape=K,active=active,source=leaf.name,sha=sha,band=hole))
    a,b,c=Q
    name='x'.join(map(str,D))+f'_m{expected}_Q_B-E35-single-outer-band.txt.gz'
    tmp=HERE/(name+'.part');sha=put(tmp,D,expected,rows())
    assert sum(q['active']for q in sizes)==expected
    tmp.replace(HERE/name)
    doc=dict(shape=D,source=file,outer=Q,exact_outer_entries=(a*b*c)**2,rank=expected,matched_reference=prior,matched_saving=prior-expected,baseline_same_full_leaves=sum(L[tuple(sorted(K))]for K in ex),widths=widths,leaves=sizes,artifact=name,sha256_uncompressed=sha,seconds=time.monotonic()-start)
    (HERE/(name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(doc,indent=2)+'\n');print({k:v for k,v in doc.items()if k!='leaves'},flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1:])))
