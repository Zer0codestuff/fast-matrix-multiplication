"""Compile an exact E37 deletion using the optimized E35 circuit prefix."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from random import Random
import gzip,sys,json,time
from compile_E35_odd_steiner import build_map, raw_module, rebase, explicit_completion, drops,trace,live,E,HERE
from optimize_E35_odd_adjoint import gauge
from e20_lane_adjoint import synth
from merge_weighted_pairs_exact import load,read

def scrape(n,mask):
    p=next(E.glob(f'{n-1}x{n-1}x{n}_m*_Q_odd_LITA_successive_defect_fill-E37-shear-0-0-3.json'));A=json.loads(p.read_text());src=E/A['source'];ta=E/(src.name.removesuffix('.txt.gz')+'-tags.json')
    tags=[(a,tuple(b),c) for a,b,c in json.loads(ta.read_text())];bad={};kept,deleted=A['kept'],A['deleted'];S=A['ori_size'];q=A['axis'];ax=(q+2)%3;rt=(q+1)%3
    with gzip.open(src,'rt') as f:
        L=load(f);assert list(map(int,L[0]))==S
        for tag,l in zip(tags,f,strict=True):
            w,H=read(l);u=defaultdict(int);v=0
            for i,c in H[q]:
                j,k=divmod(i,S[rt]);u[(kept if j==deleted else j,k)]+=c
            v=any(i%S[q]!=deleted for i,c in H[ax])
            h=tuple(j for j,w in ((q,any(u.values())),(ax,v)) if not w)
            if h:bad[tag]=h
    assert len(bad)==A['initial_rank']-A['after_zero_rank'] and A['after_zero_rank']==A['after_merge_rank']
    count=Counter(tuple(sorted(v)) for v in bad.values());assert sorted([[list(k),v] for k,v in count.items()])==sorted(A['dropped'])
    return A,(q,kept,deleted),set(tags),bad

def run(n,mask):
    t0=time.monotonic();d=n//2;t=d-2;P,Q=rebase(n);Fill,S=explicit_completion(n,mask);M=raw_module(n,False)
    meta,projection,tag_set,bad=scrape(n,mask);old_dead=drops(d,mask,True);assert meta['ori_size']==S
    tags=[(k,w,h) for f,T in trace(M,d) for (k,w,h) in T if (k,w,h) not in old_dead]
    assert len(tags)==len(tag_set) and set(tags)==tag_set, (len(tags),len(tag_set), list((set(tags)-tag_set))[:3]);D=old_dead|set(bad)
    left=[q for q in tags if q not in bad];r=len(left);assert r==meta['after_merge_rank'];syn=[k in ('tri','cube') and d in V for k,V,j in left]
    plans=[];best=None
    for fused in (False,True):
        T,O=zip(*(build_map(n,p,S,Fill,P,Q,True,True,D,tuned=True,external=True,fused=fused,project=projection) for p in (0,1,2)));assert all(len(Q)==r for Q in O)
        Z=[[gauge(C,Q,G) for G in (False,True)] for C,Q in zip(T,O)];count=[]
        for k in ((False,False,False),(True,True,False),(True,True,True)):
            (u,v,w)=[q[g] for q,g in zip(Z,k)];E0,E1=tuple(sum(live(c,X[0])[1].values()) for c,X in zip(T,(u,v)));W=[a*b*c*(-t if q else 1) for a,b,c,q in zip(u[1],v[1],w[1],syn,strict=True)]
            A,B=synth(T[2],w[0],W,'target');F0=dict(live(A,B)[1]);ell=E0+E1+sum(F0.values());plans.append(dict(fused=fused,terminal_gauge=k,linears=ell,direct=(E0,E1,ell+T[2].n-r-E0-E1),output_counts=F0))
            if best is None or ell<best[0]:best=(ell,T,(u[0],v[0]),A,B,k,fused)
    ell,T,O,A,B,k,fused=best;R=Random(519700+n);a,b,c=meta['after'];checks=0
    for trial in range(3):
        u=[F(R.randint(-3,4),R.randint(1,4)) for i in range(a*b)];v=[F(R.randint(-2,3),R.randint(1,3)) for i in range(b*c)]
        z=[x*y for x,y in zip(T[0].evaluate(u,O[0]),T[1].evaluate(v,O[1]),strict=True)];Y=A.evaluate(z,B)
        assert Y==[sum(u[i*b+j]*v[j*c+l] for j in range(b)) for l in range(c) for i in range(a)];checks+=len(Y)
    P0=dict(N=n,mask=mask,source=meta['source'],projection=projection,rank=r,linear=ell,shape=meta['after'],exact_output_checks=checks,plans=plans,selected_gauges=k,selected_fused=fused,
            parent_exact_archive=meta['path'],parent_sha256=meta['sha256_uncompressed'],vanished_counts=meta['dropped'],seconds=time.monotonic()-t0)
    (HERE/f'E37-ODD-ARITHMETIC-n{n}-axis{projection[0]}.json').write_text(json.dumps(P0,indent=2)+'\n');print({k:v for k,v in P0.items() if k!='plans'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),(0,1))
