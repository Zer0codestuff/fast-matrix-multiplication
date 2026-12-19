"""Exact flat materializer of the matched cap64 band-aware rematch witnesses."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from itertools import product,accumulate
from bisect import bisect_right
from math import gcd
import sys,time,json,gzip,hashlib
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';D0=HERE.parent/'astra-D';sys.path.insert(0,str(E))
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F04_materialize_grouped_outer import from_file,put

def run(D,strong=False,sheared=False):
    start=time.monotonic()
    W=next(g for g in json.loads((HERE/'B-E35-RAGGED-BAND-REMATCH-CAP64-broad-placements.json').read_text())['wins']if tuple(g['ordered'])==D)
    if sheared:
        G=next(g for g in json.loads((HERE/('B-E35-MATCHED-GROUPED-SHEAR-PALETTE-double-28.json' if D[0]==28 else 'B-E35-MATCHED-GROUPED-SHEAR-PALETTE-double.json')).read_text())['results']if tuple(g['shape'])==D)
        plan=G['plans'][2];assert plan is not None
        old=next(v['rank']for v in json.loads((HERE/'B-E35-STRONG-RAGGED-BAND-REMATCH-CAP64-broad-placements.json').read_text())['wins']if tuple(v['ordered'])==D);strong=True
        def rep(r):
            z,j,U,K,q,s,w0,w1=r
            if w1:
                k=K.index(max(K));assert k in (0,1) and j==0
                M=dict(missing_width=w1,perforated_leg=1 if k==1 else 2,saving=(max(K)//2)*w1)
            else:M={}
            return [z,j,U,K,q,s,M]
        W.update(rank=G['strong_incidence'],old_best=G['weak_incidence'],saving=G['weak_incidence']-G['strong_incidence'],new_groups=[rep(r)for r in plan['groups']],leafs=plan['ext'],widths=plan['widths'],shears=plan['shears'],prior_strong_ungauged=old)
    elif strong:
        prior=W['rank']
        for z,j,U,K,r,s,M in W['new_groups']:
            if M:
                d=(max(K)-1)//2;new=d*M['missing_width'];more=new-M['saving']
                I=next(q for q in W['new_groups'] if q[0]==z)
                I[4]-=more;W['rank']-=more;M['saving']=new
        W['prior_weak_band']=prior
        W['saving']=W['old_best']-W['rank']
    file=W['outer'];R=next(q for q in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if q.get('file')==file)
    Q=tuple(R['format']);X=outer_read(Q,R)
    if sheared:
        from scout_E35_outer_band_shears import modify
        X=tuple(tuple(tuple(int(v)for v in V)for V in W0)for W0 in X)
        for move in W['shears']:X=modify(X,Q,*move)
    T=[tuple(tuple((i//Q[(a+1)%3],i%Q[(a+1)%3],F(str(v)))for i,v in enumerate(list(V))if v)for a,V in enumerate(O))for O in X]
    F0=defaultdict(F)
    for X0 in T:
        for ((i,j,a),(jj,k,b),(kk,ii,c))in product(*X0):F0[i,j,jj,k,kk,ii]+=a*b*c
    ref0={(i,j,j,k,k,i):1 for i,j,k in product(*map(range,Q))}
    assert {h:v for h,v in F0.items()if v}==ref0
    widths=W['widths'] if sheared else [[(D[i]//Q[i])+((W['high_masks'][i]>>j)&1)for j in range(Q[i])]for i in range(3)]
    assert list(map(sum,widths))==list(D)
    pref=[list(accumulate((0,*U)))for U in widths]
    ex=[tuple(min(max(widths[j][i]for i,k,w in O[j]),max(widths[j][k]for i,k,w in O[(j+2)%3]))for j in range(3))for O in T]
    assert list(map(list,ex))==W['leafs']
    plans=[(j,tuple(U),tuple(K),r,M)for z,j,U,K,r,s,M in W['new_groups']]
    used={u for j,U,K,r,M in plans for u in U}
    path_by_shape={(17,16,16):E/'16x16x17_m2385_Q_odd_LITA_successive_defect_fill.txt.gz',
                  (16,16,16):E/'16x16x16_m2228_Q_even_F07S-inner-LITA.txt.gz',
                  (16,16,8):E/'16x16x8_m1230_Q_F21-inner.txt.gz',
                  (17,16,8):D0/'D43-public-leaf-cache'/'8x16x17_m1344_Q_D43-leaf.txt.gz',
                  (17,16,15):HERE/'15x16x17_m2310_Q_B-pinned-band-leaf.txt.gz',
                  (16,16,15):ROOT/'schemes/15x16x16_m2172_Q.txt.gz',
                  (14,14,14):E/'14x14x14_m1586_Q_even_F04-inner-LITA.txt.gz',
                  (14,15,14):HERE/'14x14x15_m1709_Q_odd_LITA_successive_defect_fill.txt.gz',
                  (14,15,21):HERE/'14x15x21_m2608_Q_B-pinned-band-leaf.txt.gz'}
    paths={};rank={}
    def cache(leaf,K):
        key=leaf,K
        if key not in paths:
            h,V=from_file(leaf,K);assert h==K
            paths[key]=(V,leaf,hashlib.sha256(gzip.open(leaf,'rb').read()).hexdigest())
        return paths[key]
    for i in sorted(set(range(len(T)))-used):
        K=ex[i];V,_,_=cache(path_by_shape[K],K);plans.append((0,(i,),K,len(V),{}))
    assert len({i for j,U,K,r,M in plans for i in U})==len(T)==sum(len(U)for j,U,K,r,M in plans)
    assert sum(r for j,U,K,r,M in plans)==W['rank']
    sizes=[]
    def rows():
        for j,U,K,r,M in plans:
            assert j==0
            p,b,c=K
            A=tuple((u,v,x/T[U[0]][0][0][2])for u,v,x in T[U[0]][0])
            us=[T[t][0][0][2]for t in U]
            for t,w in zip(U,us,strict=True):assert A==tuple((u,v,x/w)for u,v,x in T[t][0])
            sizes_c=list(accumulate((0,*(ex[t][2]for t in U))));assert sizes_c[-1]==c
            def phys(V,leg,x,y,w0):
                k=(leg+1)%3
                return tuple(((pref[leg][u]+x)*D[k]+pref[k][v]+y,w0*w)for u,v,w in V if x<widths[leg][u] and y<widths[k][v])
            Maps=[[phys(A,0,x,y,F(1))for x,y in product(range(p),range(b))]]
            for leg in (1,2):
                k=(leg+1)%3;Z=[]
                for x,y in product(range(K[leg]),range(K[k])):
                    if leg==1:
                        slot=bisect_right(sizes_c,y)-1;t=U[slot];e=y-sizes_c[slot]
                        Z.append(phys(T[t][leg],leg,x,e,F(1))if x<ex[t][1]else())
                    else:
                        slot=bisect_right(sizes_c,x)-1;t=U[slot];e=x-sizes_c[slot]
                        Z.append(phys(T[t][leg],leg,e,y,us[slot])if y<ex[t][0]else())
                Maps.append(Z)
            hole=None
            if M:
                leg=M['perforated_leg'];w=M['missing_width'];assert leg in (1,2)
                axis=1 if leg==1 else 0
                h0=K[axis]-1
                ii=lambda i:h0*c+i if leg==1 else i*p+h0
                absent=[i for i in range(c)if not Maps[leg][ii(i)]]
                assert len(absent)==w and absent==list(range(absent[0],absent[0]+w))
                k0=absent[0];positions=[ii(i)for i in absent]
                a=h0+1;n=c;s0=K[0] if leg==1 else K[1]
                leaf=HERE/f'{a}x{s0}x{n}_m{r}_Q_B-{"strong-" if strong else ""}row-band-hole-{h0}-{k0}-{w}.txt.gz'
                assert r+M['saving']==len(cache(path_by_shape[K],K)[0])
                hole=dict(leg=leg,indices=positions,tail_index=h0,band=list(range(k0,k0+w)),saving=M['saving'])
            else:leaf=path_by_shape[K]
            assert all(x.denominator==1 for A in Maps for B in A for _,x in B)
            Maps=[[tuple((i,int(x))for i,x in B)for B in A]for A in Maps]
            V,path,sha=cache(leaf,K);assert len(V)==r
            if hole:assert all(not any(u in hole['indices']for u,v in G[hole['leg']])for w,G in V)
            kept=0
            for w,G in V:
                W0=[None]*3
                for ax,H in enumerate(G):
                    B0=defaultdict(int);S=Maps[ax]
                    for u,x in H:
                        for i,y in S[u]:B0[i]+=x*y
                    L0=sorted((u,x)for u,x in B0.items()if x)
                    if not L0:break
                    g=gcd(*(x for u,x in L0));w*=g;W0[ax]=[(u,x//g)for u,x in L0]if g!=1 else L0
                if all(W0):kept+=1;yield w,W0
            assert kept==len(V),(U,K,kept,len(V))
            sizes.append(dict(group=U,dims=K,active=kept,source=path.name,sha=sha,band_hole=hole))
    total=W['rank'];fn=HERE/('x'.join(map(str,D))+f'_m{total}_Q_B-E35-{"sheared-" if sheared else ""}{"strong-" if strong else ""}band-rematch.txt.gz')
    tmp=fn.with_suffix('.gz.part');sha=put(tmp,D,total,rows())
    assert sum(q['active']for q in sizes)==total
    tmp.replace(fn)
    a,b,c=Q
    doc=dict(shape=D,source=file,outer_shape=Q,exact_outer_entries=a*a*b*b*c*c,rank=total,matched_predecessor=W['old_best'],matched_saving=W['saving'],prior_weak_band=W.get('prior_weak_band'),prior_strong_ungauged=W.get('prior_strong_ungauged'),shears=W.get('shears'),gross_band_saving=sum((i['band_hole']or{}).get('saving',0)for i in sizes),groups=sizes,widths=widths,cut_leaf_shapes=ex,artifact=fn.name,sha256_uncompressed=sha,secs=time.monotonic()-start)
    (HERE/(fn.name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(doc,indent=2)+'\n');print({k:v for k,v in doc.items()if k not in ('groups','cut_leaf_shapes')},flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1:4])),"--strong" in sys.argv,"--sheared" in sys.argv)
