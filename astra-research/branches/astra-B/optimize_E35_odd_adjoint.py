"""Whole-domain rational weight transfer and optimized adjoint for odd E35."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from random import Random
import json,sys,time,gc
from e20_lane_adjoint import synth
from e12_circuit import weighted_adjoint
from compile_E35_odd_steiner import build_map, raw_module, rebase, explicit_completion,drops,trace,live,HERE

def gauge(C,O,enabled):
    seen={};V=[];W=[]
    for i in O:
        k=abs(i)
        if enabled and k not in seen:
            h=k;q=F(1)
            while h>C.n and C.code[h][0]=='S':
                _,a,v=C.code[h];h=a;q*=v
            seen[k]=h,q
        if enabled:h,q=seen[k]
        else:h,q=k,F(1)
        V.append(h if i>=0 else -h);W.append(q)
    return V,W

def run(n,mask):
    t0=time.monotonic();d=n//2;t=d-2;P,Q=rebase(n);Fill,S=explicit_completion(n,mask);dead=drops(d,mask,True)
    M=raw_module(n,False);syn=[t[0] in ('tri','cube') and d in t[1] for f,tags in trace(M,d) for t in tags if t not in dead];r=len(syn)
    T={};O={};Z={};L={};plan=[]
    for p,b in product(range(3),(False,True)):
        c,v=build_map(n,p,S,Fill,P,Q,True,True,dead,tuned=True,fused=b,external=True);assert len(v)==r
        T[p,b]=c;O[p,b]=v
        for g in (False,True):
            v0,w=gauge(c,v,g);D=sum(live(c,v0)[1].values());Z[p,b,g]=(v0,w);L[p,b,g]=D
    for p in (0,1,2):print('direct',p,[(b,g,L[p,b,g]) for b,g in product((False,True),repeat=2)],flush=True)
    def model(k):
        b0,b1,b2,g0,g1,g2=k
        c=T[2,b2];o,w=Z[2,b2,g2];a,b=Z[0,b0,g0],Z[1,b1,g1]
        W=[x*y*z*(-t if q else 1) for x,y,z,q in zip(a[1],b[1],w,syn,strict=True)]
        D0,D1=L[0,b0,g0],L[1,b1,g1];return c,o,W,D0+D1
    baseline=json.loads((HERE/f'E35-ODD-STEINER-n{n}-mask{"".join(map(str,mask))}-fresh.json').read_text())['linear_upper']
    # Independently choose lower forward maps for every terminal-scale policy.
    G={(p,g):min((False,True),key=lambda b:L[p,b,g]) for p,g in product((0,1),(False,True))}
    best=None
    for b2,g0,g1,g2 in product((False,True),repeat=4):
        b0,b1=G[0,g0],G[1,g1];k=(b0,b1,b2,g0,g1,g2);c,o,w,source=model(k)
        ans={}
        for mode in ('target','small','one'):
            K,V=synth(c,o,w,mode);H,D=live(K,V);D=dict(D);v=source+sum(D.values());ans[mode]=dict(linears=v,output=D)
            if best is None or v<best[0]:best=(v,k,mode)
            del K,V,H
        plan.append(dict(choices=k,source=source,mode_costs=ans))
        print(k,{m:V['linears'] for m,V in ans.items()},'sec',round(time.monotonic()-t0,1),flush=True)
    H={'one':None,'small':None,'target':None};Lbest,k,mode=best
    c,o,w,source=model(k);K,V=synth(c,o,w,mode);R=Random(317002);Nchecks=0
    a0,a1=S[:2];c0=S[-1]
    for it in range(3):
        A=[F(R.randint(-2,3),R.randint(1,3)) for _ in range(a0*a1)];B=[F(R.randint(-2,3),R.randint(1,3)) for _ in range(a1*c0)]
        u,v=(T[p,k[p]].evaluate(A if p==0 else B,Z[p,k[p],k[p+3]][0]) for p in (0,1))
        C=K.evaluate([x*y for x,y in zip(u,v,strict=True)],V)
        assert C==[sum(A[i*a1+j]*B[j*c0+l] for j in range(a1)) for l in range(c0) for i in range(a0)]
        Nchecks+=len(C)
    out=dict(N=n,mask=mask,shape=S,rank=r,old_best=baseline,new_best=Lbest,improvement=baseline-Lbest,chosen_mode=mode,chosen_stages=k,cases=plan,
             exact_output_checks=Nchecks,scope='All selected prefix maps are independently equivalent, followed by terminal scalar redistribution and a factored output adjoint.',runtime_seconds=time.monotonic()-t0)
    (HERE/f'E35-ODD-ADJOINT-n{n}-mask{"".join(map(str,mask))}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if k!='cases'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2])))
