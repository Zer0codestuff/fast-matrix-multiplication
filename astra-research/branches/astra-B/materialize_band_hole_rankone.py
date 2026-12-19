"""Apply a separable rational output-band basis and drop only certified missing output terms."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from functools import cache
import gzip,sys,json,time,hashlib
from install_E51_column_aggregate import load,read,normalize,write
from scout_band_hole_rankone import Echelon
HERE=Path(__file__).resolve().parent

def basis(n,loc,fix):
    H=Echelon();C=[None]*n
    for i,Z in zip(loc,fix,strict=True):
        assert H.add(Z);C[i]=dict(Z)
    j=0
    for i in range(n):
        if C[i] is not None:continue
        while not H.add(((j,1),)):j+=1
        C[i]={j:1};j+=1
    A=[[F(v.get(i,0))for v in C]for i in range(n)]
    W=[r[:]+[F(i==j)for j in range(n)]for i,r in enumerate(A)]
    det=F(1)
    for i in range(n):
        h=next(j for j in range(i,n)if W[j][i]);W[i],W[h]=W[h],W[i]
        p=W[i][i];det*=p*(-1 if i!=h else 1);W[i]=[x/p for x in W[i]]
        for j in range(n):
            if j==i:continue
            u=W[j][i]
            if u:W[j]=[x-u*y for x,y in zip(W[j],W[i],strict=True)]
    assert all(W[i][j]==int(i==j)for i in range(n)for j in range(n))
    Ainv=[r[n:]for r in W]
    assert all(sum(x*y for x,y in zip(A[i],T,strict=True))==int(i==j)for i in range(n)for j,T in enumerate(zip(*Ainv)))
    return A,Ainv,det

def run(name,phase,width,startcol=0,opt=0):
    t0=time.monotonic();pa=Path(name);rep=json.loads((HERE/f'B-BAND-HOLE-{pa.name.removesuffix(".txt.gz")}-phase{phase}-width{width}.json').read_text());q=rep['largest'][opt]
    with gzip.open(pa,'rt')as f:S,r=load(f);U=tuple(read(l)for l in f)
    perm=tuple((phase+1+q)%3 for q in range(3));af,bf,cf=perm;a,b,c=shape=tuple(S[j]for j in perm)
    LA,LAinv,dL=basis(a,(a-1,),(q['shared_row_vector'],))
    J=tuple(range(startcol,startcol+width));RC,RCinv,dR=basis(c,J[:len(q['column_span'])],q['column_span'])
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
                    if v==a-1 and u in J:continue
                    R[u*a+v]+=p*q*z
        return normalize(R)
    D=[];gone=[]
    for j,(w,V)in enumerate(U):
        x,C=FC(V[cf])
        if not x:gone.append(j);continue
        v,A=FA(V[af]);z,B=FB(V[bf]);assert v and z
        D.append((w*v*z*x,(tuple(A),tuple(B),tuple(C))))
    assert set(q['terms'])<=set(gone) and len(D)<=r-q['deleted']
    name='x'.join(map(str,shape))+f'_m{len(D)}_Q_B-row-band-hole-{a-1}-{startcol}-{width}.txt.gz';h=hashlib.sha256()
    with open(HERE/(name+'.part'),'wb')as phys,gzip.GzipFile(filename='',fileobj=phys,mode='wb',mtime=0)as w:
        def put(q):h.update(q);w.write(q)
        class Sink:
            def write(self,q):put(q)
        O=Sink()
        put(f'FMMQ1 {a} {b} {c} {len(D)}\n'.encode())
        for u,v in D:write(O,u,v)
    (HERE/(name+'.part')).replace(HERE/name)
    doc=dict(source=pa.name,source_shape=S,shape=shape,axis_perm_to_source=perm,source_rank=r,rank=len(D),absent_rows=[a-1],absent_columns=list(J),omitted_source_terms=gone,rank_one_row_vector=q['shared_row_vector'],column_span=q['column_span'],L=[[str(u)for u in x]for x in LA],R=[[str(u)for u in x]for x in RC],det=[str(dL),str(dR)],archive=name,sha256_uncompressed=h.hexdigest(),seconds=time.monotonic()-t0,scope='not a full matrix multiplication leaf. One output row is absent in specified columns.')
    (HERE/(name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(doc,indent=2)+'\n');print({k:v for k,v in doc.items()if k not in ('L','R','column_span','omitted_source_terms')},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])if len(sys.argv)>4 else 0)
