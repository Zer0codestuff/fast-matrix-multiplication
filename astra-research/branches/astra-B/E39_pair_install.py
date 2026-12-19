"""Transport E39's exact B-pair kernels; audit any residual when the A gamma changes."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
from functools import cache
from math import lcm
from pathlib import Path
import gzip,hashlib,json
from complete_fmm_crop import rows
from audit_E38_exact_pair_union import apply
from merge_weighted_pairs_exact import load,read
from e12_circuit import N

def dense_tag(t):
    k,V,b=t;return k,tuple(V),b

def source_pair_relations(path,base_archive,TT,OOOO,tags,tagkey,ROOT):
    path=Path(path);raw=path.read_bytes();C=json.loads(raw);digest=hashlib.sha256(raw).hexdigest();src=ROOT/(base_archive.removesuffix('.txt.gz')+'-tags.json');left=[dense_tag(t) for t in json.loads(src.read_text())]
    I={tagkey(t):i for i,t in enumerate(tags)};alive={i for U in C['relations'] for i,w in U['items']};R0={}
    with gzip.open(ROOT/base_archive,'rt') as f:
        h=load(f);assert int(h[1])==C['old_rank']==len(tags)
        for i,line in enumerate(f):
            if i in alive:R0[i]=read(line)[1]
    V=[rows(TT[p]) for p in (0,2)];Q={};checks=0
    for i,AB in R0.items():
        u=I[tagkey(left[i])];z=F(1)
        for j,p in enumerate((0,2)):
            h,c=AB[p][0];D=V[j](OOOO[p][u]);q=D[h]/c;assert len(AB[p])==len(D) and all(D[k]==q*w for k,w in AB[p]);z*=q;checks+=len(D)
        Q[i]=z
    lift=[dict(pivot=tagkey(left[R['pivot']]),coeff=[[tagkey(left[i]),str(F(v)/Q[i])] for i,v in R['items']]) for R in C['relations']]
    return lift,checks,digest

def rref(A,pref):
    B={};chosen=[]
    for i,R in enumerate(A):
        D=dict(R)
        for j,W in B.items():apply(D,W,-D.get(j,F(0)))
        if not D:continue
        p=pref[i] if pref[i] in D else min(D,key=lambda k:(len(D),k))
        W={j:v/D[p] for j,v in D.items()};B[p]=W;chosen.append(p)
    for p,D in reversed(list(B.items())):
        for i in B:
            if i!=p:apply(B[i],D,-B[i].get(p,F(0)))
    return B,chosen

def install(TT,OOOO,W,tags,lift,tagkey,clean):
    I={tagkey(t):i for i,t in enumerate(tags)};A=[];pref=[]
    for x in lift:
        A.append({I[tagkey(t)]:F(v) for t,v in x['coeff'] if tagkey(t) in I});pref.append(I.get(tagkey(x['pivot']),-1))
    R0,R2=rows(TT[0]),rows(TT[2]);need=set.union(*map(set,A));C0={i:R0(OOOO[0][i]) for i in need};C2={i:R2(OOOO[2][i]) for i in need}
    d0=lcm(*(q.denominator for X in C0.values() for q in X.values()));d2=lcm(*(q.denominator for X in C2.values() for q in X.values()));d1=lcm(*(q.denominator for X in A for q in X.values()));
    C0={i:tuple((j,int(d0*w)) for j,w in V.items()) for i,V in C0.items()};C2={i:tuple((j,int(d2*w)) for j,w in V.items()) for i,V in C2.items()};checks=0
    mismatch=defaultdict(dict);by_row=[]
    for j,D in enumerate(A):
        R=defaultdict(int)
        for i,w in D.items():
            u=int(w*d1)
            for k,c in C0[i]:
                for l,f in C2[i]:R[k,l]+=u*c*f
        for k,r in R.items():
            if r:mismatch[k][j]=F(r)
        checks+=len(R);by_row.append(sum(bool(x) for x in R.values()))
    if not clean:assert not mismatch
    E={};
    for D in sorted(mismatch.values(),key=len):
        R=dict(D)
        for i,V in E.items():apply(R,V,-R.get(i,F(0)))
        if not R:continue
        i=min(R);E[i]={k:w/R[i] for k,w in R.items()}
        if len(E)==len(A):break
    free=[j for j in range(len(A)) if j not in E];C=[];pref0=[]
    for j in free:
        z={j:F(1)}
        for p,R in reversed(list(E.items())):
            q=-sum(c*z.get(i,F(0)) for i,c in R.items() if i!=p)
            if q:z[p]=q
        assert all(not sum(v*z.get(i,F(0)) for i,v in R.items()) for R in mismatch.values())
        R={}
        for i,q in z.items():apply(R,A[i],q)
        if R:C.append(R);pref0.append(pref[j])
    U,kill=rref(C,pref0);P=set(kill);assert all(set(D)&P=={p} for p,D in U.items())
    t=TT[1];old=OOOO[1];O=list(old);J=defaultdict(list);ops=0
    for p,D in U.items():
        q=N(t,old[p]);
        for i,v in D.items():
            if i==p:continue
            J[i].append((-W[p]*v/W[i])*q);ops+=1
    for i,V in J.items():O[i]=(N(t,O[i])+sum(V,t.zero)).x
    Y=[tuple(q for j,q in enumerate(V) if j not in P) for V in (OOOO[0],O,OOOO[2])];Z=[v for j,v in enumerate(W) if j not in P]
    return Y,Z,dict(pair_rank_reduction=len(P),old_relations=len(lift),altered_kernel_row_rank=len(E),exact_pair_rows=checks,mismatches_by_candidate=by_row,changed_B_factors=len(J),literal_B_additions=ops,pivots=[tags[i] for i in kill])
