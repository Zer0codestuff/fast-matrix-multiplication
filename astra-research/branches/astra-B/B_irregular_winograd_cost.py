"""Formally cost the same shared Winograd DAG on arbitrary positive 2-block partitions."""
from pathlib import Path
from collections import defaultdict, Counter
from itertools import product, permutations
import sys,json,time
from e12_circuit import Tape
from evaluate_mod_fmm import live
from complete_fmm_crop import rows
from replay_E51_coupled_51x62x62 import RULES as STRASSEN,winograd_certificate
HERE=Path(__file__).resolve().parent
WINOGRAD=tuple(winograd_certificate()['outer_signs'])

def lin_mask(t,indices,rs,cs,xb,yb):
    return [t.atom(indices+j) if rs[j//2]>=xb and cs[j%2]>=yb else t.zero for j in range(4)]

def wiring(t,p,mode,raw):
    if mode=='winograd-direct':
        if p<2:return [sum((v[a]*raw[a]for a in range(4)if v[a]),t.zero)for v in (X[p]for X in WINOGRAD)]
        return [sum((v[2][q]*raw[a]for a,v in enumerate(WINOGRAD)if v[2][q]),t.zero)for q in range(4)]
    if mode in ('winograd','winograd-share-C12'):
        if p==0:
            s1=raw[2]+raw[3];s2=s1-raw[0];s3=raw[0]-raw[2];s4=raw[1]-s2
            return [raw[0],raw[1],s4,raw[3],s1,s2,s3]
        if p==1:
            t1=raw[1]-raw[0];t2=raw[3]-t1;t3=raw[3]-raw[1];t4=t2-raw[2]
            return [raw[0],raw[2],raw[3],t4,t1,t2,t3]
        p0,p1,p2,p3,p4,p5,p6=raw
        u1=p0+p1;u2=p0+p5;u3=u2+p6;u4=u2+p4
        return [u1,u4+p2,u3-p3,u4+p6 if mode=='winograd-share-C12' else u3+p4]
    if p<2:return [sum((v[a]*raw[a]for a in range(4) if v[a]),t.zero)for v in (X[p]for X in STRASSEN)]
    p0,p1,p2,p3,p4,p5,p6=raw
    return [p0+p3-p4+p6,p2+p4,p1+p3,(p0-p1)+p2+p5]

def rectangular_parts(R):
    m,M=sorted(R)
    return [(1,m)]+([(m+1,M-m)] if m!=M else [])

def leaf_shapes(part,rule):
    A,B,C=part
    def max_at(v,x,side):
        return max(x[i//2 if side==0 else i%2] for i,d in enumerate(v)if d)
    out=[]
    for a,b,c in rule:
        u=min(max_at(a,A,0),max_at(c,A,0))
        v=min(max_at(a,B,1),max_at(b,B,0))
        w=min(max_at(b,C,1),max_at(c,C,1))
        out.append((u,v,w))
    return out

def cost(part,mode):
    rule=WINOGRAD if mode.startswith('winograd') else STRASSEN
    leaves=leaf_shapes(part,rule)
    P0=[rectangular_parts(r)for r in part];C0=[];pane=[];Qn=0;guards=0
    for p,(u,v) in enumerate(((0,1),(1,2),(0,2))):
        q=0
        for (i,x),(j,y) in product(P0[u],P0[v]):
            T=Tape(4 if p<2 else 7)
            if p<2:
                Y=lin_mask(T,0,part[u],part[v],i,j)
                Z=wiring(T,p,'winograd' if mode=='winograd-pane' else mode,Y);ex=rows(T)
                for j0,(z,cs) in enumerate(zip(Z,rule,strict=True)):
                    assert ex(z.x)=={i:w for i,w in enumerate(cs[p])if w and Y[i].x};guards+=1
                seen=[z.x for k,z in enumerate(Z)if leaves[k][u]>=i and leaves[k][v]>=j]
            else:
                Y=[T.atom(k)if leaf[u]>=i and leaf[v]>=j else T.zero for k,leaf in enumerate(leaves)]
                Z=wiring(T,p,'winograd' if mode=='winograd-pane' else mode,Y);ex=rows(T)
                if mode=='winograd-pane':
                    Z1=wiring(T,p,'winograd-share-C12',Y);mask=[k for k in range(4)if part[u][k//2]>=i and part[v][k%2]>=j]
                    assert all(ex(z0.x)==ex(z1.x) for z0,z1 in zip(Z,Z1,strict=True))
                    p0=sum(live(T,[Z[k].x for k in mask])[1].values());p1=sum(live(T,[Z1[k].x for k in mask])[1].values())
                    if p1<p0:Z=Z1
                for i0,z in enumerate(Z):
                    assert ex(z.x)=={k:q[2][i0]for k,q in enumerate(rule)if q[2][i0] and Y[k].x};guards+=1
                seen=[z.x for k,z in enumerate(Z)if part[u][k//2]>=i and part[v][k%2]>=j]
            L=sum(live(T,seen)[1].values());q+=L*x*y
            pane.append((p,i,j,x,y,L))
        C0.append(q)
    # Verify both the coefficient masking and the shared addition wiring on
    # every common/tail incidence class of every leg, independent of sizes.
    def active(v,i,j):return [k for k in range(4)if part[v][k//2]>=i and part[v+1 if v<2 else 2][k%2]>=j]
    for (i,_),(j,_),(k,_) in product(*P0):
        validA=active(0,i,j);validB=active(1,j,k)
        validC=[z for z in range(4)if part[0][z//2]>=i and part[2][z%2]>=k]
        Q=defaultdict(int)
        for l,(a,b,c) in zip(leaves,rule,strict=True):
            if l[0]<i or l[1]<j or l[2]<k:continue
            for u,v,w in product(validA,validB,validC):Q[u,v,w]+=a[u]*b[v]*c[w];Qn+=1
        R={ (2*u+v,2*v+w,2*u+w):1 for u,v,w in product(range(2),repeat=3) if 2*u+v in validA and 2*v+w in validB and 2*u+w in validC}
        assert {k:v for k,v in Q.items()if v}==R,(part,mode,i,j,k)
    return dict(mode=mode,partitions=part,local_leaves=leaves,panel_colors=pane,outer_parts=C0,outer_linear=sum(C0),formal_masked_replay_atoms=Qn,exact_panel_wiring_forms=guards)

def best(part,lookup=None):
    seen=set();portfolio=[]
    for u in permutations(range(3)):
        for f in product(range(2),repeat=3):
            P=tuple((part[i][f0],part[i][1-f0])for i,f0 in zip(u,f,strict=True))
            for mode in ('winograd-pane','winograd','strassen'):
                if (P,mode) in seen:continue
                seen.add((P,mode));r=cost(P,mode)
                r.update(axis_perm=u,flip=f)
                if lookup is not None:r['rank']=sum(lookup[tuple(sorted(t))] for t in r['local_leaves'])
                portfolio.append(r)
    return sorted(portfolio,key=lambda q:(q.get('rank',0),q['outer_linear'],q['partitions']))

def run():
    start=time.monotonic();tests=0;W={}
    for a,b,n in product((7,13,25,26),(4,7,12,25),(5,11,31)):
        if a<b:continue
        part=((a,b),(n,n),(n,n));s,w=cost(part,'strassen'),cost(part,'winograd')
        assert w['outer_linear']==4*n*n+(4*a+7*b)*n,(a,b,n,w)
        assert s['outer_linear']==5*n*n+(4*a+9*b)*n,(a,b,n,s)
        assert Counter(w['local_leaves'])==Counter(s['local_leaves']);tests+=1
    D=best(((26,25),(31,31),(31,31)),{(25,31,31):12223,(26,31,31):12366})
    R=D[0];assert R['rank']==86133 and R['outer_linear']==12493
    all_patterns=[]
    for f in product(range(2),repeat=3):
        part=tuple((2,1)if flag==0 else (1,2)for flag in f)
        t0=cost(part,'strassen');t1=cost(part,'winograd');t2=cost(part,'winograd-pane');A0,B0,C0=f
        def gates(q):return [tuple(x[-1]for x in q['panel_colors']if x[0]==i)for i in range(3)]
        assert t1['local_leaves']==t2['local_leaves']
        assert gates(t0)==[(5,1,1,0),(5,1,1,0),(8,3,3,1)]
        assert gates(t1)==[(4,1,1,0),(4,1,1,0),(7,3+C0,3,1+A0*C0)]
        assert gates(t2)==[(4,1,1,0),(4,1,1,0),(7,3,3,1+A0*C0)]
        all_patterns.append(dict(flip=f,plain_panels=gates(t0),winograd_panels=gates(t1),shared_tail_panels=gates(t2)))
    cases=[((26,25),(31,30),(31,30)),((25,22),(31,27),(31,19)),((5,4),(7,6),(11,6)),((7,7),(9,9),(11,11))]
    for part in cases:
        dp=best(part);W[str(part)]=dict(best=dp[0],modes=len(dp))
    K=dict(verified_row_only_count_formula_fixtures=tests,all_patterns=all_patterns,worked_best=R,other_shape_costs=W,params='common/tail panels; per-gate arithmetic counts; orientation/flips verified against formal masked outer tensor',seconds=time.monotonic()-start)
    (HERE/'B-E51-IRREGULAR-WINOGRAD-OUTER-COST.json').write_text(json.dumps(K,indent=2)+'\n')
    print(K,flush=True)
if __name__=='__main__':run()
