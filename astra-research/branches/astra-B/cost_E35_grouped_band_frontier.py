"""Conservative exact scalar ledger of a shared outer DAG and specialized local circuits."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from itertools import product,accumulate
from bisect import bisect_right
import json,sys,time
from e12_circuit import Tape
from evaluate_mod_fmm import live
from materialize_B_E35_band_rematch import outer_read,ROOT,from_file,HERE,E,D0

def ledger(T,O,transpose=False):
    live0,C=live(T,O)
    nz=sum(0<i<=T.n for i in live0)
    adjustments=sum(bool(i)for i in O)-nz if transpose else 0
    return dict(nontrivial=dict(C),n_in_live=nz,n_out_live=sum(bool(i)for i in O),transpose=adjustments,linear=sum(C.values())+adjustments)

def leaf_cost(V,K):
    T=[Tape(K[i]*K[(i+1)%3])for i in range(3)];O=[[]for _ in range(3)]
    for w,G in V:
        for i,Q in enumerate(G):
            Z=sum((T[i].atom(j)*F(c)for j,c in Q),T[i].zero)
            O[i].append((Z*w if i==2 else Z).x)
    return sum(ledger(A,B,i==2)['linear']for i,(A,B)in enumerate(zip(T,O,strict=True)))

def run(nc):
    t0=time.monotonic();D=(49,64,nc)
    ref=json.loads((HERE/'B-E35-RAGGED-BAND-REMATCH-CAP64-broad-placements.json').read_text())
    W=next(g for g in ref['wins']if tuple(g['ordered'])==D)
    file=W['outer'];R=next(q for q in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if q.get('file')==file);Q=tuple(R['format'])
    T=[tuple(tuple((i//Q[(a+1)%3],i%Q[(a+1)%3],F(str(v)))for i,v in enumerate(list(V))if v)for a,V in enumerate(O))for O in outer_read(Q,R)]
    widths=[[(D[i]//Q[i])+((W['high_masks'][i]>>j)&1)for j in range(Q[i])]for i in range(3)]
    pref=[list(accumulate((0,*U)))for U in widths]
    ex=[tuple(min(max(widths[j][i]for i,k,w in O[j]),max(widths[j][k]for i,k,w in O[(j+2)%3]))for j in range(3))for O in T]
    assert list(map(list,ex))==W['leafs']
    plans=[(j,tuple(U),tuple(K),r,M)for z,j,U,K,r,s,M in W['new_groups']]
    used={u for j,U,K,r,M in plans for u in U}
    P={(17,16,16):E/'16x16x17_m2385_Q_odd_LITA_successive_defect_fill.txt.gz',
       (16,16,16):E/'16x16x16_m2228_Q_even_F07S-inner-LITA.txt.gz',
       (16,16,8):E/'16x16x8_m1230_Q_F21-inner.txt.gz',
       (17,16,8):D0/'D43-public-leaf-cache'/'8x16x17_m1344_Q_D43-leaf.txt.gz',
       (17,16,15):HERE/'15x16x17_m2310_Q_B-pinned-band-leaf.txt.gz',
       (16,16,15):ROOT/'schemes/15x16x16_m2172_Q.txt.gz'}
    # Existing unpunctured E35 shared compiler, other known leaves evaluated
    # with a reproducible signed-interned sparse DAG endpoint.
    L={}
    for i in sorted(set(range(len(T)))-used):
        K=ex[i];_,V=from_file(P[K],K);plans.append((0,(i,),K,len(V),{}))
    tapes=[Tape(D[i]*D[(i+1)%3])for i in range(3)];needs=[[]for _ in range(3)];profiles=[]
    for j,U,K,r,mask in plans:
        assert j==0
        p,b,c=K
        A=tuple((u,v,x/T[U[0]][0][0][2])for u,v,x in T[U[0]][0]);us=[T[t][0][0][2]for t in U]
        for t,w in zip(U,us,strict=True):assert A==tuple((u,v,x/w)for u,v,x in T[t][0])
        split=list(accumulate((0,*(ex[t][2]for t in U))));assert split[-1]==c
        def phys(V,leg,x,y,w0):
            k=(leg+1)%3;t=tapes[leg]
            return sum((t.atom((pref[leg][u]+x)*D[k]+pref[k][v]+y)*(w0*w)for u,v,w in V if x<widths[leg][u] and y<widths[k][v]),t.zero)
        Maps=[[phys(A,0,x,y,F(1))for x,y in product(range(p),range(b))]]
        for leg in (1,2):
            k=(leg+1)%3;Z=[]
            for x,y in product(range(K[leg]),range(K[k])):
                if leg==1:
                    a0=bisect_right(split,y)-1;t=U[a0];e=y-split[a0]
                    Z.append(phys(T[t][leg],leg,x,e,F(1))if x<ex[t][1]else tapes[leg].zero)
                else:
                    a0=bisect_right(split,x)-1;t=U[a0];e=x-split[a0]
                    Z.append(phys(T[t][leg],leg,e,y,us[a0])if y<ex[t][0]else tapes[leg].zero)
            Maps.append(Z)
        for k,Z in enumerate(Maps):needs[k].extend(v.x for v in Z)
        if not mask and K not in L:
            _,V=from_file(P[K],K);assert len(V)==r
            L[K]=leaf_cost(V,K)
        if not mask:profiles.append(dict(group=U,shape=K,rank=r,linear=L[K],cost_scheme='exact sparse shared signed DAG with weighted transpose'))
        else:
            assert U==(0,47)and K==(17,16,16)and all(not Maps[2][q*p+16].x for q in range(8))
            leaves=[HERE/'17x16x16_m2368_Q_B-row-band-hole-16-0-8-structured-cost.json',HERE/'17x16x16_m2321_Q_B-strong-row-band-hole-16-0-8-rref-structured-cost.json']
            q,q1=[json.loads(path.read_text())for path in leaves]
            assert q['rank']==r and q1['rank']==r-47
            profiles.append(dict(group=U,shape=K,rank=r,linear=q['linear_upper'],rank_strong=q1['rank'],linear_strong=q1['linear_upper'],cost_scheme='exact compiled masked structured leaf',weak_leaf_cost=leaves[0].name,strong_leaf_cost=leaves[1].name))
    outs=[ledger(T,Q,j==2)for j,(T,Q)in enumerate(zip(tapes,needs,strict=True))]
    outer=sum(A['linear']for A in outs);weak=sum(A['linear']for A in profiles)+outer;strong=sum(A.get('linear_strong',A['linear'])for A in profiles)+outer
    r0=sum(A['rank']for A in profiles);r1=sum(A.get('rank_strong',A['rank'])for A in profiles);assert r0==W['rank'] and r1==r0-47
    doc=dict(shape=D,outer_source=file,outer_linear=outer,outer_ledger=outs,prior_rank=r0,rank=r1,prior_linear=weak,linear=strong,difference=weak-strong,profiles=profiles,secs=time.monotonic()-t0,scope='matched same outer maps, same other leaves and exactly the same projected local tensor; signed copies free, count adds and nonunit constants')
    (HERE/f'B-E35-STRONG-GROUPED-ARITHMETIC-49x64x{nc}.json').write_text(json.dumps(doc,indent=2)+'\n');print({k:v for k,v in doc.items()if k!='profiles'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
