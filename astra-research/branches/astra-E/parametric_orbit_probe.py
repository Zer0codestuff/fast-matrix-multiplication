"""E08: identify common symbolic support templates across (2d−5,2d,2d)."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
import gzip, json
from paired_permutation_audit import transform, index_maps, perm_for
from orbit_canonical_archive import archive

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
SIZES={13:'21x26x26_m7513_Q.txt.gz',14:'23x28x28_m9268_Q.txt.gz',15:'25x30x30_m11271_Q.txt.gz',16:'27x32x32_m13538_Q.txt.gz'}


def as_tuple(v):
    z,a,b=v
    return tuple(tuple(tuple(pair) for pair in f) for f in z),a,b


def bulk_candidate(w,P,d,labels):
    # Fingerprint active vertices by per-role, per-color incidence, with
    # absolute coefficients so all true twins necessarily have the same key.
    D=set(labels);rows={i:Counter() for i in labels}
    for r,vec in enumerate(w[0]):
        Q=P[(r+1)%3];A=P[r];vd=len(Q)
        for k,x in vec:
            h,t=divmod(k,vd);u,v=A[h],Q[t]
            for i,j,side in ((u,v,0),(v,u,1)):
                if i>=2*d or i%d not in D:continue
                if j>=2*d or j%d not in D:key=('fixed',j)
                else:key=('active',j//d,i%d==j%d)
                rows[i%d][(r,side,i//d,key,abs(x))]+=1
    bins=defaultdict(list)
    for i,c in rows.items():bins[tuple(sorted(c.items()))].append(i)
    best=[]
    for group in sorted(bins.values(),key=len,reverse=True):
        if len(group)<=len(best):break
        comps=[]
        for i in group:
            for fixed in comps:
                j=fixed[0]
                M=perm_for(P,{i:j,j:i,i+d:j+d,j+d:i+d},d)
                if transform(w,index_maps(M),[{},{},{}])==w:
                    fixed.append(i);break
            else:comps.append([i])
        best=max(comps+[best],key=len)
    assert len(best)>=4
    return best


def templates(P,d,labels,term,bulk):
    D=sorted(set(labels)-set(bulk));assert len(D)<=3
    coords=[]
    for r,Ax in enumerate(P):
        fixed=[j for j in Ax if j>=2*d or j%d not in labels]
        lookup={j:i for i,j in enumerate(fixed)};out=[]
        for i in Ax:
            if i in lookup:out.append((0,lookup[i],0,i))
            elif i%d in bulk:out.append((2,0,i//d,i%d))
            else:out.append((1,D.index(i%d),i//d,i%d))
        coords.append(out)
    forms=[]; W,a,b=term
    raw=[]
    for r,mat in enumerate(W):
        A=coords[r];B=coords[(r+1)%3];n=len(B)
        out={}
        for p,v in mat:
            i,j=divmod(p,n);x,y=A[i],B[j]
            k=x[:3]+y[:3]+(int(x[0]==y[0]==2 and x[3]==y[3]),)
            if k in out: assert out[k]==v
            else:out[k]=v
        # Any missing coordinate with the same bulk symbol would violate
        # invariance. Compare expected fibre size with the actual term support.
        expected=0
        for k in out:
            if k[0]==k[3]==2:expected+=len(bulk)*(1 if k[-1] else len(bulk)-1)
            elif k[0]==2 or k[3]==2:expected+=len(bulk)
            else:expected+=1
        assert expected==len(mat)
        raw.append(out)
    C=[]
    for perm in permutations(range(len(D))):
        support=[];co=[];w=F(a,b)
        for out in raw:
            def rs(k):
                k=list(k)
                if k[0]==1:k[1]=perm[k[1]]
                if k[3]==1:k[4]=perm[k[4]]
                return tuple(k)
            data=sorted((rs(k),v) for k,v in out.items())
            scale=data[0][1];w*=scale
            support.append(tuple(k for k,v in data));co.append(tuple(F(v,scale) for k,v in data))
        C.append((tuple(support),tuple(co),w))
    return min(C),len(D)


def collect(d):
    name=SIZES[d];recipes=json.load(gzip.open(ROOT/'recipes.json.gz','rt'))
    path=HERE/name.replace('.txt.gz','.orbits.json.gz')
    if not path.exists():
        groups=[[i] for i in range(5)]+[list(range(5,d-1)),[d-1]]
        archive(ROOT/'schemes'/name, recipes[name],dict(paired_vertex_components=groups))
    P=json.loads(gzip.decompress(path.read_bytes()))
    G=max(P['paired_groups'],key=len);s=defaultdict(list);ktypes=Counter();n=0
    for _,q,a in P['reps']:
        w=as_tuple(a);T,k=templates(P['original_axes'],d,G,w,bulk_candidate(w,P['original_axes'],d,G))
        mask,cf,ww=T
        s[mask].append((cf,ww,q,k));ktypes[k,q]+=1;n+=1
    return s,ktypes


def compare(ds):
    data=[collect(d) for d in ds]; tables=[x[0] for x in data]
    common=set.intersection(*map(set,tables));unique=[k for k in common if all(len(x[k])==1 for x in tables)]
    samew=0;samef=0;linear=0;linear_cf=0
    for k in unique:
        xx=[T[k][0] for T in tables];vs=[x[1] for x in xx]
        samew+=len(set(vs))==1;samef+=len({x[0] for x in xx})==1
        linear+=all((vs[i]-vs[0])*(ds[1]-ds[0])==(vs[1]-vs[0])*(ds[i]-ds[0]) for i in range(len(ds)))
        cf=[tuple(y for z in x[0] for y in z) for x in xx]
        linear_cf+=all(all((v[i]-v[0])*(ds[1]-ds[0])==(v[1]-v[0])*(ds[i]-ds[0]) for i in range(len(ds))) for v in zip(*cf))
    out=dict(d=ds,template_count_by_d=[sum(map(len,t.values())) for t in tables],
                support_masks_per_d=[len(t) for t in tables],common_masks=len(common),unique_common_masks=len(unique),
                constant_weights=samew,constant_all_factor_ratios=samef,affine_weight_count=linear,
                affine_all_factor_ratios_count=linear_cf,
                orbit_types_by_d=[sorted((k,q,n) for (k,q),n in stats.items()) for _,stats in data])
    return out


if __name__=='__main__':print(json.dumps(compare((13,14,15,16)),indent=2))
