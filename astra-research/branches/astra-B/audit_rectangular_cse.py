"""Recheck a compiled certificate against the gzip tensor, using exact integers."""
from pathlib import Path
import gzip,hashlib,json,sys
from scheme_source import by_file
from fractions import Fraction as F
P=Path(__file__).absolute().parents[3]
cert=Path(sys.argv[1]);D=json.loads(cert.read_text())
if 'variants' in D:
    meta=D
    meta_fallback=json.loads(Path(D.get("meta_file",cert.name.replace("TWO-PARENTS-", "META-FOREST-"))).read_text()) if "recipes" in D["variants"][0] else None
    D=json.loads(Path(D.get("forest_file", f'FOREST-{meta["shape"][0]}x{meta["shape"][1]}x{meta["shape"][2]}-certificate.json')).read_text())
else:meta=None
source,csvrow,alias=by_file(D['scheme'])
digest=hashlib.sha256(gzip.open(source,'rb').read()).hexdigest()
assert digest==csvrow['sha256_uncompressed']
f=gzip.open(source,'rt')
magic,m,n,p,r=f.readline().split();assert magic=='FMMQ1';m,n,p,r=map(int,(m,n,p,r))
assert r==D['rank']==int(csvrow['products'])
F0=[];F1=[];F2=[];den=0
for h,line in enumerate(f):
    b=list(map(int,line.split()));i=2
    den+=int(abs(b[0])!=b[1])
    for U in (F0,F1,F2):
        N=b[i];p0=i+1;i=p0+2*N
        U.append(tuple(zip(b[p0:i:2],b[p0+1:i:2])))
    assert i==len(b)
assert h+1==r and den==D['weight_scalings']
def synth(R,T):
    d={}
    for j,c in T:
        for i,k in R[j].items():d[i]=d.get(i,0)+c*k
    return {i:k for i,k in d.items() if k}
def audit(X,nx):
    assert X['source_inputs']==nx
    R=[{j:1} for j in range(nx)]
    scale=set();a=0
    def inspect(t):
        nonlocal a
        a+=len(t)-1
        for j,c in t:
            if abs(c)!=1:scale.add((j,abs(c)))
        return synth(R,t)
    for i,j,c,d in X['helpers']:R.append(inspect([(i,c),(j,d)]))
    Y=[inspect(r) for r in X['final_rows']]
    assert a==X['additions'] and len(scale)==X['scalars']
    Z=[{i:sgn*c for i,c in Y[j].items()} for j,sgn in X['aliases']]
    assert len(Z)==X['source_outputs']
    return Z,a,len(scale)
def target_map(W,n0,reverse):
    if not reverse:return list(map(dict,W))
    Y=[{} for _ in range(n0)]
    for i,r in enumerate(W):
        for j,c in r:Y[j][i]=c
    return Y
totalA,S=0,den
for item,W,n0,t in zip(D['circuits'],(F0,F1,F2),(m*n,n*p,p*m),range(3)):
    rev=item['orientation']=='transpose'
    Z=target_map(W,n0,rev);nx=r if rev else n0
    if 'forest_tree' in item:
        T,a,z=audit(item['residual_circuit'],nx)
        M={};verify_a=0
        for w,(j,p,s,_) in zip(T,item['forest_tree'],strict=True):
            if p==-1:M[j]=w
            else:
                M[j]=synth([M[p],w],[(0,s),(1,1)]);verify_a+=1
        assert verify_a==item['forest_head_adds']
        result=[{i:s*c for i,c in M[j].items()} for j,s in item['forest_aliases']]
        a+=verify_a
    else:result,a,z=audit(item,nx)
    assert result==Z
    offset=(n0-r if rev else 0)+(r-n0 if t==2 else 0)
    assert item['circuit_additions']==a+offset and z==item['scalars']
    if meta is not None:
        alt=meta['variants'][t]
        code=item['residual_circuit'];R=[{i:1} for i in range(nx)]
        for i,j,c,d in code['helpers']:R.append(synth(R,[(i,c),(j,d)]))
        M0={};reach=set();mults=set();aa=0
        def replay(variant):
            target={};need=set();sc=set();ad=0;ss=len(R);pairs=0
            if 'recipe' in variant:
                rows=((j,U+([(ss+p,s0)] if p>=0 else [])) for j,p,s0,U in variant['recipe'])
            else:rows=variant['recipes']
            for j,row in rows:
                assert j not in target and row
                d={}
                for x,c in row:
                    assert 0<=x and c
                    h=R[x] if x<ss else target[x-ss]
                    for i,k in h.items():d[i]=d.get(i,0)+c*k
                    if x<ss:need.add(x)
                    if abs(c)!=1:sc.add((x,abs(c)))
                target[j]={i:k for i,k in d.items() if k}
                ad+=len(row)-1
                pairs+=int(len(row)==2 and all(x>=ss for x,c in row))
            assert [{i:s0*c for i,c in target[j].items()} for j,s0 in item['forest_aliases']]==Z
            for j in range(len(code['helpers'])-1,-1,-1):
                if nx+j not in need:continue
                u,v,c0,d0=code['helpers'][j];need.update([u,v]);ad+=1
                if abs(c0)!=1:sc.add((u,abs(c0)))
                if abs(d0)!=1:sc.add((v,abs(d0)))
            assert [ad+offset,len(sc)]==[variant['additions'],variant['scalars']]
            assert sum(i>=nx for i in need)==variant['live_helpers']
            if 'two_target_ops' in variant:assert pairs==variant['two_target_ops']
            return ad,len(sc)
        if meta_fallback is not None:
            aa,az=replay(meta_fallback['variants'][t])
            assert alt['previous']==min(a+offset+z,aa+offset+az)
            if aa+az<a+z:a,z=aa,az
        aa,az=replay(alt)
        if aa+az<a+z:a,z=aa,az
    totalA+=a+offset;S+=z
if meta is None:assert totalA==D['certified_ops']['additions'] and S==D['certified_ops']['scalars']
else:assert totalA+S==meta['best']
print(f'{D["scheme"]}: {r} products; {totalA} additions/subtractions plus {S} scalars = {totalA+S}. Exact forms, SHA and counts check.')
