"""Exact off-target coefficient and certificate audit for fixed FMM decompositions."""
from pathlib import Path
from fractions import Fraction as Q
import itertools,json,gzip,sys,hashlib
from collections import Counter
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent/'ultra4-growth-313'))
from wells import local,convertT
from replay import original
sys.path.insert(0,str(P.parent/'ultra4-signed-roundoff'))
from signed import strassen
# This script is executed as __main__; "replay" imported above is the previous branch.
def load():
    fl=P.parent/'ultra4-growth-313'/'ternary313-controller.json.gz'
    z=gzip.decompress(fl.read_bytes())
    assert hashlib.sha256(z).hexdigest()=='2e1f59e57d326035db68907d44bfc081f4f1048dc13ee9c8f768a46eb0f80e9f'
    c=json.loads(z)
    return [('Strassen',*strassen()),('Wells 313 published',convertT(local()),(7,7,9)),
            ('A255 ternary 313',original(313),(7,7,9)),('Ternary 314 reference',original(314),(7,7,9)),
            ('Phase-controller ternary 313',[c[k] for k in ('left','right','output')],(7,7,9))]
def calc(T,sh):
    m,n,p=sh
    def cell(i,j,k):return(i*n+j,j*p+k,k*m+i)
    def bad(v):
        a,b,c=v;i,j=divmod(a,n);j2,k=divmod(b,p);k2,i2=divmod(c,m)
        return tuple(v for v,neq in zip("ijk",(i!=i2,j!=j2,k!=k2)) if neq)
    def ham(v):return len(bad(v))
    target={cell(*t):t for t in itertools.product(range(m),range(n),range(p))}
    exact=Counter();tot=Counter();anchors=set();ext=Counter();chg=Counter();direction=Counter()
    for u,v,w in zip(*T):
        if not (any(u) and any(v) and any(w)):continue
        X=[{i:x for i,x in enumerate(z) if x}for z in [u,v,w]]
        def mag(t):
            a,b,c=t
            return abs(X[0].get(a,0)*X[1].get(b,0)*X[2].get(c,0))
        tagged=[(mag(c),c,t)for c,t in target.items() if mag(c)]
        Tmass=Q(0);C=Counter()
        for ((i,x),(j,y),(k,z)) in itertools.product(*(r.items() for r in X)):
            h=ham((i,j,k));q=x*y*z;exact[i,j,k]+=q;tot[i,j,k]+=abs(q)
            ext[f'with_{h}_mismatches']+=abs(q);direction[''.join(bad((i,j,k)))]+=abs(q)
            Tmass+=abs(q)
        if tagged:
            w0,c0,t0=max(tagged);anchors.add(c0)
            for w1,c1,t1 in tagged:
                if c1==c0:continue
                q=sum(a!=b for a,b in zip(t0,t1))
                if q==1:
                    # Use one t coordinate different from anchor, all others at anchor.
                    s=[tuple(c1[i] if i==j else c0[i]for i in range(3))for j in range(3) if c1[j]!=c0[j]]
                    assert len(s)==2 and sum(mag(i)for i in s)>=2*w1
                    chg['single_axis_secondary']+=w1
                else:
                    s=[tuple(c0[i] if i==j else c1[i]for i in range(3))for j in range(3)]
                    assert len(s)==3 and sum(mag(i)for i in s)>=3*w1
                    chg['two_or_more_axes_secondary']+=w1
                assert all(ham(a) in (1,2) and a not in C for a in s)
                for a in s:C[a]=mag(a)
        if tagged:
            G={}
            ledger=Counter()
            for w1,c1,t1 in tagged:
                if c1==c0:continue
                for d in range(3):
                    if c1[d]!=c0[d]:G.setdefault((d,c1[d]),[]).append((w1,c1,t1))
            for (d,x),v0 in G.items():
                a=tuple(x if i==d else c0[i]for i in range(3));assert ham(a)in (1,2)
                b=[tuple(c0[i]if i==d else c1[i]for i in range(3))for _,c1,_ in v0]
                assert all(ham(z)in(1,2)for z in b)
                ll,r=(d+1)%3,(d+2)%3
                crosses=[]
                for (_,v,_),(_,w,_) in itertools.permutations(v0,2):
                    z=tuple(x if i==d else v[i]if i==ll else w[i]for i in range(3))
                    assert ham(z)==1;crosses.append(z)
                s=[a,*b,*crosses]
                assert sum(mag(t)for t in s)>=2*sum(w for w,_,_ in v0)
                for t in s:ledger[t]+=1
            assert all(v<=3-ham(t)for t,v in ledger.items())
            chg['group_charged_mass']+=sum(mag(t)*v for t,v in ledger.items())
            ds=[(q,sum(a!=b for a,b in zip(t,t0)))for q,c,t in tagged if c!=c0]
            assert sum(mag(t)*v for t,v in ledger.items())>=sum(q*(4 if h==1 else 6)for q,h in ds)
        for a,b in C.items():chg[f'charged_{ham(a)}_mismatches']+=b
    assert all(exact[t]==int(t in target)for t in exact.keys()|target.keys())
    off=max((v,t)for t,v in tot.items() if ham(t))
    near=max((v,t)for t,v in tot.items() if ham(t)in(1,2))
    peak=[sum(v for t,v in tot.items() if t[2]==i and ham(t))for i in range(m*p)]
    rank=sum(all(any(x)for x in row)for row in zip(*T))
    uncovered=set(target)-anchors
    assert ext['with_1_mismatches']+ext['with_2_mismatches']>=2*len(uncovered)>=2*(m*n*p-rank)
    assert sum(tot[t]for t in uncovered)<=chg['single_axis_secondary']+chg['two_or_more_axes_secondary']
    assert chg['charged_1_mismatches']+chg['charged_2_mismatches']>=2*chg['single_axis_secondary']+3*chg['two_or_more_axes_secondary']
    score=ext['with_1_mismatches']/Q(2)+ext['with_2_mismatches']/Q(3)
    assert score>=sum(tot[t]for t in uncovered)
    assert 2*ext['with_1_mismatches']+ext['with_2_mismatches']>=chg['group_charged_mass']>=4*sum(tot[t]for t in uncovered)
    assert sum(i*ext[f'with_{i}_mismatches']for i in range(1,4))>=6*(m*n*p-rank)
    assert sum(ext[f'with_{i}_mismatches']for i in range(1,4))>=Q(10,3)*(m*n*p-rank)
    clean=sum(not v for v in peak);assert clean*n<=rank
    J=lambda x:[Q(x).numerator,Q(x).denominator]
    return {'shape':list(sh),'rank':rank,'coefficient_equations':m*n*p*m*n*p,
            'clean_outputs':clean,'weighted_leakage':J(score),'directional_masses':{k:J(v)for k,v in sorted(direction.items())},
            'anchor_union':len(anchors),'no_anchor':len(uncovered),'uncovered_mass':J(sum(tot[t]for t in uncovered)),
            'mismatch_masses':{str(k):J(ext[f'with_{k}_mismatches'])for k in range(4)},
            'charged_and_secondary':{k:J(v)for k,v in chg.items()},'max_off':J(off[0]),'max_off_witness_indices':off[1],
            'max_near':J(near[0]),'max_near_witness_indices':near[1],'max_total_leak_by_output':J(max(peak))}
if __name__=='__main__':
    out={name:calc(T,shape) for name,T,shape in load()}
    f=P/'audit.json'
    if '--verify' in sys.argv:assert json.loads(f.read_text())==json.loads(json.dumps(out))
    else:f.write_text(json.dumps(out,indent=2)+'\n')
    for k,d in out.items():print(k,d['rank'],d['no_anchor'],d['mismatch_masses'],d['max_off'])
