"""Independent exact-row kernel union beyond the explicit physical E38 completion."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from functools import cache
from math import gcd,lcm
from pathlib import Path
import gzip,hashlib,json,sys,time
from E37_odd_deleted_row_fill import predicted_multi,multi_ghost,tkey
from compile_E35_odd_steiner import build_map, raw_module, rebase, explicit_completion, drops,trace,live,E,HERE
from complete_fmm_crop import rows
from merge_weighted_pairs_exact import load,read

def apply(D,C,a):
    if not a:return D
    for k,v in C.items():
        x=D.get(k,F(0))+a*v
        if x:D[k]=x
        else:D.pop(k,None)
    return D

def primitive(D):
    g=lcm(*(x.denominator for x in D.values()));Z={u:int(w*g) for u,w in D.items()};h=gcd(*Z.values());return {u:v//h for u,v in Z.items()}

def run(n,cut,certificate):
    start=time.monotonic();d=n//2;t0=d-2;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,1));M=raw_module(n,False)
    meta,projection,bad=predicted_multi(n,cut);old=drops(d,(0,1),True);dead=old|set(bad)
    tags=[(k,w,h) for f,T in trace(M,d) for (k,w,h) in T if (k,w,h) not in dead];idx={v:i for i,v in enumerate(tags)};raw_rank=len(tags);assert raw_rank==meta['after_merge_rank']
    keep,H=multi_ghost(idx,d,cut);W=[F(-t0 if t[0] in ('tri','cube') and d in t[1] else 1) for t in tags]
    A,U=build_map(n,0,S,Fill,P,Q,True,True,dead,tuned=True,external=True,project=projection,row_ghost=True);X=meta['after'][0]*meta['after'][1]
    @cache
    def derivative(i):
        if i<0:return {p:-v for p,v in derivative(-i).items()}
        if i<=X:return {}
        if i<=A.n:return {i-X-1:F(1)}
        k,x,y=A.code[i]
        if k=='S':return {j:v*y for j,v in derivative(x).items()}
        return apply(dict(derivative(x)),derivative(y),F(1))
    G=defaultdict(dict)
    for i,v in enumerate(U):
        D={}
        for j,q in derivative(v).items():apply(D,H[j],q)
        for p,q in D.items():G[p][i]=-W[i]*q/W[p]
    assert all([G[p].get(q,0) for q in keep]==[int(q==p) for q in keep] for p in keep)
    G=dict(G);Fcube={};rules=json.load(open(E/'E38-odd-multishear-cubic-pair-identity.json'))
    for J in combinations(cut,3):
        def cv(T):k,V,b=T;return idx[tkey((k,tuple(J[i] for i in V),b))]
        for rule in rules:
            p=cv(rule['pivot']);D={cv(t):F(v) for t,v in rule['terms']};assert p not in G and not set(keep)&set(D)
            Fcube[p]={i:q/D[p] for i,q in D.items()}
    G.update(Fcube);p0=set(G);assert all(p0&set(Q)=={p} for p,Q in Fcube.items());
    # The physical rows may not yet be clear on the extra cubic pivot columns.
    for p in keep:
        for j,Y in Fcube.items():apply(G[p],Y,-G[p].get(j,F(0)))
    assert all(set(R)&p0=={p} for p,R in G.items())
    R0=certificate.read_bytes();data=json.loads(R0);assert all(x['violations']==0 for x in data)
    Aname=certificate.name.split('-E38-exact')[0];source=E/(Aname+'.txt.gz');stag=[(k,tuple(v),r) for k,v,r in json.load(open(E/(Aname+'-tags.json')))];assert set(stag)==set(tags)
    need={i for y in data for i,w in y['expanded']};src={}
    with gzip.open(source,'rt') as f:
        h=load(f)
        for i,l in enumerate(f):
            if i in need:src[i]=read(l)[1]
    T,O=zip(*(build_map(n,p,S,Fill,P,Q,True,True,dead,tuned=True,external=True,project=projection) for p in (1,2)));RR=list(map(rows,T));ratio={};checks=0
    for i,R in src.items():
        j=idx[stag[i]];q=F(1)
        for n0,L in enumerate(R[1:]):
            h,v=L[0];X=RR[n0](O[n0][j]);r=X[h]/v;assert len(X)==len(L) and all(X[c]==r*w for c,w in L);q*=r;checks+=len(L)
        ratio[i]=q
    E0={};duds=0;spectrum=[]
    for i,X in enumerate(data):
        V={idx[stag[j]]:F(w)/ratio[j] for j,w in X['expanded']};
        for p in list(set(V)&p0):apply(V,G[p],-V[p]);
        for p,D in E0.items():apply(V,D,-V.get(p,F(0)))
        if not V:duds+=1;continue
        prefer=idx[stag[X['source_pivot']]];p=prefer if prefer in V else min(V,key=lambda j:(tags[j][0] not in ('vert','boundary','tri'),j));D={i:w/V[p] for i,w in V.items()};E0[p]=D
        spectrum.append(dict(source=i,pivot=tags[p],remaining_support=len(D)))
    for p,V in reversed(list(E0.items())):
        for q,D in E0.items():
            if q!=p and p in D:apply(D,V,-D[p])
    assert all(set(V)&set(E0)=={p} for p,V in E0.items());assert all(not set(V)&p0 for p,V in E0.items())
    exact=0
    for p,V in E0.items():
        D=defaultdict(int)
        ints=primitive(V)
        q=lcm(*(c.denominator for j in V for J in RR[0](O[0][j]).values() for c in (J,)))
        w=lcm(*(c.denominator for j in V for J in RR[1](O[1][j]).values() for c in (J,)))
        for j,v in ints.items():
            for i,a in RR[0](O[0][j]).items():
                for k,b in RR[1](O[1][j]).items():D[i,k]+=v*int(a*q)*int(b*w)
        assert not any(D.values()),tags[p];exact+=len(D)
    dig=hashlib.sha256(R0).hexdigest();Z=dict(N=n,shape=meta['after'],cuts=cut,original_shear=raw_rank,physical_pivots=len(keep),cubic_pivots=len(Fcube),
        source_kernel_dimension=len(data),shared_or_dependent=duds,new_pivots=len(E0),rank=raw_rank-len(G)-len(E0),native_relations=spectrum,
        independent_exact_pair_rows=exact,source_factor_entries_checked=checks,source_certificate=certificate.name,source_sha256=dig,
        equations=[dict(pivot=tags[p],terms=[(tags[i],str(w)) for i,w in sorted(D.items())]) for p,D in E0.items()],seconds=time.monotonic()-start)
    (HERE/f'E38-PAIR-UNION-n{n}-k{len(cut)}.json').write_text(json.dumps(Z,indent=2)+'\n');print({k:v for k,v in Z.items() if k not in ('equations','native_relations')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),Path(sys.argv[3]))
