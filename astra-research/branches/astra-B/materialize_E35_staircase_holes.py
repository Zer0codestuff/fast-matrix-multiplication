"""Packed exact E35 multiple nested missing bands, using one common column flag."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from functools import cache
import gzip,sys,json,time,hashlib
from install_E51_column_aggregate import load,read,normalize,write
from scout_band_hole_rankone import factor,Echelon
from materialize_band_hole_rankone import basis
HERE=Path(__file__).resolve().parent

def band_price(d,widths):
    """Guaranteed rank saving on the supplied tagged families."""
    T=[w for w in sorted(widths,reverse=True)[:d-1]if w]
    available=set(range(d));saved=0;slots=[]
    for w in T:
        if w>=d:
            saved+=2*d+1;slots.append(None);continue
        K=[p for p in available if p<w]
        if K:
            p=max(K);slots.append(p);available.remove(p);saved+=2*w
        else:
            slots.append(None);saved+=w
    for j,p in enumerate(slots):
        if p is None:
            v=min(available);slots[j]=v;available.remove(v)
    return saved,slots

def run(name,holes):
    t0=time.monotonic();pa=Path(name)
    with gzip.open(pa,'rt')as f:S,r=load(f);U=tuple(read(l)for l in f)
    d=S[0]//2;assert S==(2*d,2*d,2*d+1)
    perm=af,bf,cf=(2,0,1);a,b,c=shape=tuple(S[j]for j in perm)
    assert all(0<=i<a and all(0<=j<c for j in T)for i,T in holes.items())
    J=sorted(holes,key=lambda i:(-len(holes[i]),i));assert all(holes[x]>=holes[y]for x,y in zip(J,J[1:]))
    assigned=tuple(J[:d-1]);h0=[i for i in range(d)if i!=3][:len(assigned)]
    lower,slots=band_price(d,[len(holes[i])for i in assigned]);assert len(slots)==len(assigned)
    new_order=sorted(range(c),key=lambda j:(-sum(j in holes[i]for i in assigned),j))
    assert all(set(new_order[:len(holes[i])])==holes[i]for i in assigned)
    tf=pa.with_name(pa.name.removesuffix('.txt.gz')+'-tags.json')
    T={(k,tuple(v),z):i for i,(k,v,z) in enumerate(json.loads(tf.read_text()))}
    def raw(tag):return factor(U[T[tag]][1][1],a)
    rho=[raw(('edge',(i,0),8)if i else ('vert',(0,),0))[0]for i in range(d)]
    H=Echelon();assert all(H.add(u)for u in rho)
    Q={p:h for p,h in zip(slots,h0,strict=True)};si=iter(i for i in range(d)if i not in h0)
    flag=tuple(rho[Q[p]if p in Q else next(si)]for p in range(d));R0=[];expected=[]
    for ext,h in zip(assigned,h0,strict=True):
        w=len(holes[ext]);v0=raw(('vert',(h,),0))[1];R0.append(v0);Z=Echelon()
        for u in flag[:w]:Z.add(u)
        keys=[('edge',(i,h),s)for i in range(d)if i!=h for s in (8,11)]+[('vert',(h,),0),('vert',(h,),5),('boundary',(h,),26)]
        assert all(t in T for t in keys)
        for t in keys:
            u,v=raw(t);assert v==v0
            if not Z.reduce(u):expected.append(T[t])
    assert len(set(expected))==len(expected)>=lower,(len(expected),lower,h0,slots)
    LA,LAinv,dL=basis(a,assigned,R0)
    RC,RCinv,dR=basis(c,new_order[:d],flag)
    mask_id=hashlib.sha256(repr(sorted((i,sorted(V))for i,V in holes.items())).encode()).hexdigest()[:10]
    P0=[tuple((j,v)for j,v in enumerate(W)if v)for W in LA];P1=[tuple((j,v)for j,v in enumerate(W)if v)for W in RC]
    Q0=[tuple((j,v)for j,v in enumerate(W)if v)for W in zip(*LAinv)];Q1=[tuple((j,v)for j,v in enumerate(W)if v)for W in zip(*RCinv)]
    @cache
    def FA(X):
        R=defaultdict(F)
        for h,z in X:
            i,j=divmod(h,b)
            for k,v in P0[i]:R[k*b+j]+=v*z
        return normalize(R)
    @cache
    def FB(X):
        R=defaultdict(F)
        for h,z in X:
            i,j=divmod(h,c)
            for k,v in P1[j]:R[i*c+k]+=v*z
        return normalize(R)
    @cache
    def FC(X):
        R=defaultdict(F)
        for h,z in X:
            k,i=divmod(h,a)
            for u,p in Q1[k]:
                for v,q in Q0[i]:
                    if u in holes.get(v,()):continue
                    R[u*a+v]+=p*q*z
        return normalize(R)
    D=[];gone=[]
    for j,(w,V)in enumerate(U):
        x,C=FC(V[cf])
        if not x:gone.append(j);continue
        v,A=FA(V[af]);z,B=FB(V[bf]);assert v and z
        D.append((w*v*z*x,(tuple(A),tuple(B),tuple(C))))
    assert set(expected)<=set(gone) and len(D)<=r-lower
    name='x'.join(map(str,shape))+f'_m{len(D)}_Q_B-multirow-band-{mask_id}.txt.gz';h=hashlib.sha256()
    with open(HERE/(name+'.part'),'wb')as phys,gzip.GzipFile(filename='',fileobj=phys,mode='wb',mtime=0)as w:
        def put(q):h.update(q);w.write(q)
        class Sink:
            def write(self,q):put(q)
        O=Sink()
        put(f'FMMQ1 {a} {b} {c} {len(D)}\n'.encode())
        for u,v in D:write(O,u,v)
    (HERE/(name+'.part')).replace(HERE/name)
    doc=dict(source=pa.name,source_shape=S,shape=shape,axis_perm_to_source=perm,source_rank=r,rank=len(D),holes={k:sorted(v)for k,v in holes.items()},active_rows=list(assigned),row_directions=R0,column_flag=flag,band_lower_bound=lower,chosen_source_terms=expected,omitted_source_terms=gone,L=[[str(u)for u in x]for x in LA],R=[[str(u)for u in x]for x in RC],det=[str(dL),str(dR)],archive=name,sha256_uncompressed=h.hexdigest(),seconds=time.monotonic()-t0,scope='not a full matrix multiplication leaf. One output row is absent in specified columns.')
    (HERE/(name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(doc,indent=2)+'\n');print({k:v for k,v in doc.items()if k not in ('L','R','column_span','omitted_source_terms')},flush=True)
if __name__=='__main__':run(sys.argv[1],{int(i):set(V)for i,V in json.loads(sys.argv[2]).items()})
