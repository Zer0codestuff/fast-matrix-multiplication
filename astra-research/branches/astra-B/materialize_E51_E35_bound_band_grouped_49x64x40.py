"""E35 output band specialization in the matched ragged common-A solution."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product,accumulate
from bisect import bisect_right
from math import gcd
import sys,time,json,gzip,hashlib
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';D0=HERE.parent/'astra-D';sys.path.insert(0,str(E))
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F04_materialize_grouped_outer import from_file,put

def run():
    start=time.monotonic();D=(49,64,40)
    ref=json.loads((E/'F06-RAGGED-VS-PUBLISHED-HOMOGENEOUS-cap64-plus-F05.json').read_text())
    W=next(g for g in ref['largest']if tuple(g['dims'])==D)
    source=json.loads((E/'F03-OUTER-COMMON-GROUPING-cap64-mode1.json').read_text())['sources'][W['outer_id']]
    Q=tuple(source['shape']);file=source['file']
    R=next(q for q in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if q.get('file')==file)
    X=outer_read(Q,R);assert len(X)==source['rank']
    T=[tuple(tuple((i//Q[(a+1)%3],i%Q[(a+1)%3],F(str(v)))for i,v in enumerate(list(V))if v)for a,V in enumerate(O))for O in X]
    B=defaultdict(F)
    for X0 in T:
        for ((i,j,a),(jj,k,b),(kk,ii,c))in product(*X0):B[i,j,jj,k,kk,ii]+=a*b*c
    ref0={(i,j,j,k,k,i):1 for i,j,k in product(*map(range,Q))}
    assert {h:v for h,v in B.items()if v}==ref0
    widths=[[(D[i]//Q[i])+int(j<D[i]%Q[i])for j in range(Q[i])]for i in range(3)]
    pref=[list(accumulate((0,*U)))for U in widths]
    E0=[tuple(min(max(widths[j][i]for i,k,w in O[j]),max(widths[j][k]for i,k,w in O[(j+2)%3]))for j in range(3))for O in T]
    special=(0,47);assert E0[0]==(16,16,8)and E0[47]==(17,16,8)
    plans=[(j,tuple(U),tuple(K),r)for j,U,K,r in W['groups']];used={u for j,U,K,r in plans for u in U}
    path_by_shape={(17,16,16):E/'16x16x17_m2385_Q_odd_LITA_successive_defect_fill.txt.gz',
                  (16,16,16):E/'16x16x16_m2228_Q_even_F07S-inner-LITA.txt.gz',
                  (16,16,8):E/'16x16x8_m1230_Q_F21-inner.txt.gz',
                  (17,16,8):D0/'D43-public-leaf-cache'/'8x16x17_m1344_Q_D43-leaf.txt.gz'}
    paths={};rank={}
    for K,p in path_by_shape.items():
        h,V=from_file(p,K);assert h==K
        paths[K]=(V,p,hashlib.sha256(gzip.open(p,'rb').read()).hexdigest());rank[K]=len(V)
    for i in sorted(set(range(len(T)))-used):
        K=E0[i];plans.append((0,(i,),K,rank[K]))
    assert len({i for j,U,K,r in plans for i in U})==len(T)==sum(len(U)for j,U,K,r in plans)
    assert sum(r for j,U,K,r in plans)==W['rank']==56804
    path=HERE/'17x16x16_m2368_Q_B-row-band-hole-16-0-8.txt.gz'
    log=json.loads((HERE/(path.name.removesuffix('.txt.gz')+'.verify.log')).read_text());assert log['violations']==0 and log['rank']==2368
    h,V=from_file(path,(17,16,16));assert h==(17,16,16)and len(V)==2368
    spec=(V,path,hashlib.sha256(gzip.open(path,'rb').read()).hexdigest());sizes=[]
    dims=[(0,c)for c in range(8)]
    def rows():
        for j,U,K,r in plans:
            assert j==0
            is_special=U==special
            p,b,c=K
            A=tuple((u,v,x/T[U[0]][0][0][2])for u,v,x in T[U[0]][0])
            us=[T[t][0][0][2]for t in U]
            for t,w in zip(U,us,strict=True):assert A==tuple((u,v,x/w)for u,v,x in T[t][0])
            sizes_c=list(accumulate((0,*(E0[t][2]for t in U))));assert sizes_c[-1]==c
            def phys(V,leg,x,y,w0):
                k=(leg+1)%3
                return tuple(((pref[leg][u]+x)*D[k]+pref[k][v]+y,w0*w)for u,v,w in V if x<widths[leg][u] and y<widths[k][v])
            M0=[ [phys(A,0,x,y,F(1))for x,y in product(range(p),range(b))] ]
            for leg in (1,2):
                k=(leg+1)%3;M=[]
                for x,y in product(range(K[leg]),range(K[k])):
                    if leg==1:
                        slot=bisect_right(sizes_c,y)-1;t=U[slot];e=y-sizes_c[slot]
                        M.append(phys(T[t][leg],leg,x,e,F(1))if x<E0[t][1]else())
                    else:
                        slot=bisect_right(sizes_c,x)-1;t=U[slot];e=x-sizes_c[slot]
                        M.append(phys(T[t][leg],leg,e,y,us[slot])if y<E0[t][0]else())
                M0.append(M)
            if is_special:
                assert K==(17,16,16) and all(not M0[2][q*p+16]for q in range(8))
            assert all(x.denominator==1 for A in M0 for B in A for _,x in B)
            M0=[[tuple((i,int(x))for i,x in B)for B in A]for A in M0]
            V,path,sha=spec if is_special else paths[K];assert len(V)==r-17*is_special
            kept=0
            for w,G in V:
                W0=[None]*3
                for ax,H in enumerate(G):
                    B0=defaultdict(int);S=M0[ax]
                    for u,x in H:
                        for i,y in S[u]:B0[i]+=x*y
                    L0=sorted((u,x)for u,x in B0.items()if x)
                    if not L0:break
                    g=gcd(*(x for u,x in L0));w*=g;W0[ax]=[(u,x//g)for u,x in L0]if g!=1 else L0
                if all(W0):kept+=1;yield w,W0
            assert kept==len(V),(U,K,kept,len(V))
            sizes.append(dict(group=U,dims=K,active=kept,source=path.name,sha=sha,band_hole=([16],list(range(8)))if is_special else None))
    total=W['rank']-17;fn=HERE/'49x64x40_m56787_Q_B-E35-band-grouped-leaf.txt.gz'
    sha=put(fn,D,total,rows())
    assert sum(q['active']for q in sizes)==total
    doc=dict(shape=D,source=file,outer_shape=Q,exact_outer_entries=3136,rank=total,matched_predecessor=W['rank'],saving=17,groups=sizes,widths=widths,cut_leaf_shapes=E0,artifact=fn.name,sha256_uncompressed=sha,secs=time.monotonic()-start)
    (HERE/(fn.name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(doc,indent=2)+'\n');print({k:v for k,v in doc.items()if k not in ('groups','cut_leaf_shapes')},flush=True)
if __name__=='__main__':run()
