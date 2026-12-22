#!/usr/bin/env python3
"""Exact all torus signatures, two ordinary real order-11 packets or one ordinary tangent packet.
No claim about arbitrary boundary arcs of the projected secant, nor generic 22 rank.
"""
from itertools import product
import json
from pathlib import Path
from verify_C1157_octonion_rational_23_self_contained import target,P,SIG
from scout_C1169_order11_support_and_phase import scan,phvec,rat_zero_forces
from scout_C1170_order11_forced_zero_lattice import hermite,entail
from verify_C1160_octonion_local_compression import rat_rref

def split_exact():
    idx={n:i for i,n in enumerate(P)}
    T={}
    for q in product(range(8),repeat=3):
        a=b=0
        for bits in product(range(2),repeat=3):
            v=tuple(idx[(x//2)*2+e] for x,e in zip(q,bits))
            term=target(*v)
            if not term:continue
            for i in v:term*=SIG[i]
            for i in range(3):term*=(-1)**(q[i]*bits[i])
            c=(sum(bits)%4)
            a+=term*(int(c==0)-int(c==2))
            b+=term*(int(c==1)-int(c==3))
        assert b==0 and a in (-4,0,4)
        T[q]=a
    assert sum(v!=0 for v in T.values())==32
    M=[[sum((1 if q[i]%2==0 else -1) for i in range(3) if j==4*i+q[i]//2) for j in range(12)] for q in T if T[q]]
    assert len(rat_rref(M)[1])==8
    return T,M

def allweights(p,mat):
    z,ps=rat_rref(mat);f=[i for i in range(12) if i not in ps]
    for r in product(range(p),repeat=len(f)):
        if not any(r):continue
        w=[0]*12
        for i,k in zip(f,r):w[i]=k
        for i,j in enumerate(ps):w[j]=(-sum(int(z[i][k].numerator)*pow(int(z[i][k].denominator),-1,p)*w[k] for k in f))%p
        assert all(not sum(a*b for a,b in zip(w,r0))%p for r0 in mat)
        j=next(i for i,s in enumerate(w) if s)
        if w[j]!=1:continue # a group generator can be raised to any nonzero power.
        yield [[s for v in w[4*i:4*i+4] for s in (v,-v%p)] for i in range(3)]

def trivial_fixed(T,ww,p,tr):
    fixed=[set(i for i,v in enumerate(w) if v==0) for w in ww]
    # One full regular orbit and any number of fixed terms, or only fixed terms.
    nz=[q for q in tr if T[q] and any(q[i] not in fixed[i] for i in range(3))]
    z=[q for q in tr if not T[q] and any(q[i] not in fixed[i] for i in range(3))]
    forced=[set(q[i]//2 for q in nz) for i in range(3)]
    return len(nz),next((q for q in z if all(q[i]//2 in forced[i] for i in range(3))),None)

if __name__=='__main__':
 T,mat=split_exact();out=[];W=list(allweights(11,mat));assert len(W)==1464
 seen={}; fails=[]
 for b,ww in enumerate(W):
    tr=[q for q in product(range(8),repeat=3) if q<tuple(t^1 for t in q) and sum(ww[i][q[i]] for i in range(3))%11==0]
    fixed_case=trivial_fixed(T,ww,11,tr)
    code=tuple(tr)
    if code in seen:continue
    seen[code]=b
    z=scan(T,ww,11)
    s=z['regular_phase_survivors'];t=z['tangent_linear_survivors']
    fullonly=len(s)==1 and all(v==3 for i in 'ABC' for v in s[0][i])
    ZR=[phvec(q)[:12] for q in tr if not T[q]]; M,N,ok=hermite(ZR,[1]*len(ZR));ma=[[abs(a) for a in v] for v in ZR];res=None
    for q in tr:
        if not T[q]:continue
        r=phvec(q)[:12];abs_entail=rat_zero_forces(ma,[abs(a) for a in r]);parity=entail(M,N,r);
        if abs_entail and parity==1:res=q;break
    if t or not fullonly or (ok and res is None) or fixed_case[1] is None:fails.append((b,ww))
    out.append(dict(idx=b,weight=ww,signature=[2*len(tr),[x.count(0) for x in ww]],forced_zero_target_coordinate=res,zero_system_consistent=ok,phase_rank=len(M),phase_zero_rows=len(ZR),trivial_fixed_nonzeros=fixed_case[0],trivial_fixed_witness=fixed_case[1],tangent_survivors=t,regular_full_only=fullonly,regular_support_survivors=s if not fullonly else []))
    if len(out)%100==0:print(b,len(out),len(fails),flush=True)
 Path('C-FMM-1171-ORDER11-TORUS-EXACT-ALL-SIGNATURES.json').write_text(json.dumps(dict(generators_reduced=len(W),distinct_supports=len(seen),cases=out,failures=fails),indent=2)+'\n')
 print('generators',len(W),'distinct invariant mask',len(seen),'fails',len(fails),flush=True)
 assert not fails, fails[:2]
