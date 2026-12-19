"""Transfer independently certified E37 pair kernels onto an exact staged circuit."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
from functools import cache
import gzip,hashlib,json,sys,time
from sympy import Matrix
from compile_E37_odd_shear import scrape
from compile_E35_odd_steiner import build_map, raw_module, rebase, explicit_completion, drops,trace,live,E,HERE, N
from optimize_E35_odd_adjoint import gauge
from e20_lane_adjoint import synth
from merge_weighted_pairs_exact import load,read
from complete_fmm_crop import rows

def run(n,path,gauge_path=None,gauge_mode='triangle',aggregate=False):
    start=time.monotonic();d=n//2;t=d-2;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,1));M=raw_module(n,False)
    meta,projection,tags,bad=scrape(n,(0,1));D=drops(d,(0,1),True)|set(bad)
    active=[(k,w,h) for f,T in trace(M,d) for (k,w,h) in T if (k,w,h) not in D];r=len(active);idx={v:i for i,v in enumerate(active)}
    archived=[(k,tuple(w),h) for k,w,h in json.load(open(str(E/meta['path']).removesuffix('.txt.gz')+'-tags.json'))];assert set(archived)==set(active)
    R0=path.read_bytes();C=json.loads(R0);dig=hashlib.sha256(R0).hexdigest()
    if isinstance(C,dict):
        C=[dict(source_pivot=x['pivot'],expanded=x['items'],violations=0) for x in C['relations']]
    assert C and all(k['violations']==0 for k in C)
    snapshot=HERE/f'E37-RAW-CERTIFICATE-n{n}-{dig[:12]}.json';snapshot.write_bytes(R0)
    need={i for q in C for i,s in q['expanded']};piv0=[q['source_pivot'] for q in C];assert all(p in need for p in piv0)
    with gzip.open(E/meta['path'],'rt') as f:
        h=load(f);assert int(h[1])==r;terms={i:read(l) for i,l in enumerate(f) if i in need}
    T,O=zip(*(build_map(n,p,S,Fill,P,Q,True,True,D,tuned=True,external=True,fused=False,project=projection) for p in (0,1,2)));O=list(map(list,O))
    W=[F(-t if v[0] in ('tri','cube') and d in v[1] else 1) for v in active]
    L=[rows(c) for c in T];ratio={};checks=0
    for i,(w,tri) in terms.items():
        j=idx[archived[i]];R=[]
        for p,(maprow,V) in enumerate(zip(L,tri)):
            x=maprow(O[p][j]);h,c=next(iter(V));s=x[h]/c;assert s and len(x)==len(V) and all(x[g]==s*v for g,v in V),(i,p)
            R.append(s);checks+=len(V)
        assert W[j]*R[0]*R[1]*R[2]==w,(i,archived[i],W[j],R,w);ratio[i]=R[1]*R[2]
    K=[]
    for q in C:K.append({i:F(w)/ratio[i] for i,w in q['expanded']})
    inde=Matrix([[C1.get(p,F(0)) for p in piv0] for C1 in K]);iv=inde.inv();assert inde*iv==Matrix.eye(len(K))
    coeff=[]
    for j in range(len(K)):
        V={}
        for i in need:
            v=sum(F(iv[j,k])*s.get(i,F(0)) for k,s in enumerate(K));
            if v:V[i]=v
        assert all(V.get(p,0)==(i==j) for i,p in enumerate(piv0));coeff.append(V)
    # The normalized C factors leave the synthetic weight in an external channel.
    # Move each eliminated A contribution into the other A leaves without changing that channel.
    origA=O[0][:];apps=Counter();PIV=[idx[archived[i]] for i in piv0];A=T[0];changed=set();coeff_saved=defaultdict(list)
    for p,V in zip(PIV,coeff,strict=True):
        for i,g in V.items():
            j=idx[archived[i]]
            if j in PIV:continue
            v=-g*W[p]/W[j];coeff_saved[j].append((active[p],str(v)))
    APPLY={j:{idx[p]:F(w) for p,w in V} for j,V in coeff_saved.items()};gauge_nodes=0;gauge_terms=0
    if gauge_path:
        from scout_E37_pair_patch_arc_gauge import arcs,tag
        J=json.loads(gauge_path.read_text());G=defaultdict(list)
        for q in J['results']:
            p=idx[tag(q['pivot'])];assert p in PIV
            for u,w in q['cached_arc_updates']:G[tuple(u)].append((PIV.index(p),F(w)))
        auxiliary=(len(PIV),G,gauge_mode);Y,V=build_map(n,0,S,Fill,P,Q,True,True,D,tuned=True,external=True,project=projection,ghost=auxiliary)
        @cache
        def clone(i):
            if not i:return A.zero
            if i<0:return -clone(-i)
            if i<=A.n:return A.atom(i-1)
            if i<=Y.n:return N(A,origA[PIV[i-A.n-1]])
            k,x,y=Y.code[i];return clone(x)+clone(y) if k=='A' else clone(x)*y
        # Exact derivative only in the added ghost coordinates. This is cheaper
        # than expanding the original physical factor coefficients a second time.
        @cache
        def derivative(i):
            if i<0:return {p:-v for p,v in derivative(-i).items()}
            if i<=A.n:return {}
            if i<=Y.n:return {PIV[i-A.n-1]:F(1)}
            k,x,y=Y.code[i]
            if k=='S':return {p:w*y for p,w in derivative(x).items()}
            q=dict(derivative(x))
            for p,w in derivative(y).items():
                z=q.get(p,F(0))+w
                if z:q[p]=z
                else:q.pop(p,None)
            return q
        for j,t0 in enumerate(active):
            if j in PIV:continue
            corrections=derivative(V[j]);
            if not corrections:continue
            O[0][j]=clone(V[j]).x;gauge_terms+=1
            R=APPLY.setdefault(j,{})
            for p,s in corrections.items():
                q=R.get(p,F(0))-s
                if q:R[p]=q
                else:R.pop(p,None)
        gauge_nodes=sum(map(len,G.values()))
    for j,V in APPLY.items():
        if not V:continue
        if aggregate:
            op=sum((v*N(A,origA[p]) for p,v in sorted(V.items())),A.zero)
            O[0][j]=(N(A,O[0][j])+op).x
        else:
            for p,v in V.items():O[0][j]=(N(A,O[0][j])+v*N(A,origA[p])).x
        apps.update(V.values());changed.add(j)
    kill=set(PIV);O=[tuple(j for k,j in enumerate(Q) if k not in kill) for Q in O];W=tuple(w for k,w in enumerate(W) if k not in kill)
    menu=[];best=None
    for k in ((False,False,False),(True,True,False),(True,True,True)):
        U,V=zip(*(gauge(c,o,w) for c,o,w in zip(T,O,k,strict=True)));D0,D1=[sum(live(c,o)[1].values()) for c,o in zip(T[:2],U[:2])];X=[a*b*c*d for a,b,c,d in zip(W,*V,strict=True)]
        B,Z=synth(T[2],U[2],X,'target');out=dict(live(B,Z)[1]);ell=D0+D1+sum(out.values());item=dict(linear=ell,scales=k,output_ops=out,direct=(D0,D1,ell+T[2].n-len(W)-D0-D1));menu.append(item)
        if best is None or ell<best[0]:best=(ell,U,B,Z,item)
    ell,U,B,Z,item=best;R=Random(519700+n);a,b,c=meta['after'];dense=0
    for trial in range(3):
        u=[F(R.randint(-3,4),R.randint(1,4)) for i in range(a*b)];v=[F(R.randint(-2,3),R.randint(1,3)) for i in range(b*c)]
        z=[x*y for x,y in zip(T[0].evaluate(u,U[0]),T[1].evaluate(v,U[1]),strict=True)];Y=B.evaluate(z,Z)
        assert Y==[sum(u[i*b+j]*v[j*c+l] for j in range(b)) for l in range(c) for i in range(a)];dense+=len(Y)
    out=dict(N=n,shape=meta['after'],rank=len(W),linear=ell,comparative_unpatched_rank=r,independent_pivots=len(PIV),certificate_source=snapshot.name,certificate_sha256=dig,
             pivot_tags=[active[p] for p in PIV],changed_factors=len(changed),arc_pivot_additions=gauge_nodes,arc_grafted_factors=gauge_terms,arc_gauge_source=None if gauge_path is None else gauge_path.name,arc_gauge_mode=None if gauge_path is None else gauge_mode,aggregate=aggregate,residual_by_tag=[(active[j],[(active[p],str(v)) for p,v in sorted(C.items())]) for j,C in sorted(APPLY.items()) if C],patched_additions=sum(apps.values()),coefficients=[(str(x),n) for x,n in sorted(apps.items())],
             exact_source_factor_coefficient_checks=checks,dense_exact_output_checks=dense,selected=item,choices=menu,coefficients_by_tag=[(active[j],v) for j,v in sorted(coeff_saved.items())],seconds=time.monotonic()-start)
    (HERE/(f'E37-ODD-PAIR-PATCH-n{n}-k{len(PIV)}-{dig[:12]}'+('-arc-'+gauge_mode if gauge_path else '')+('-aggregate' if aggregate else '')+'.json')).write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if k not in ('choices','coefficients_by_tag','residual_by_tag')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]) if len(sys.argv)>3 else None,sys.argv[4] if len(sys.argv)>4 else 'triangle','--aggregate' in sys.argv)
