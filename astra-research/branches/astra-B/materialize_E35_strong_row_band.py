"""E35 via axis reversal: compressed exact d*width one-row band projection."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from functools import cache
import gzip,sys,json,time,hashlib
from install_E51_column_aggregate import load,read,normalize,write
from scout_band_hole_rankone import factor,Echelon
from materialize_band_hole_rankone import basis
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-E'))
from compose_E20_exact_rectangular import permute
def rref_span(V):
    H=Echelon()
    assert all(H.add(u)for u in V)
    J=sorted(H.R)
    for i in reversed(J):
      for j in J:
        if j>=i:break
        q=H.R[j].get(i,0)
        if not q:continue
        for k,w in H.R[i].items():
          v=H.R[j].get(k,0)-q*w
          if v:H.R[j][k]=v
          else:H.R[j].pop(k,None)
    return tuple(tuple(sorted(H.R[i].items()))for i in J)

def run(name,width,startcol=0,row=-1,rref=False,candidates=None):
    t0=time.monotonic();pa=Path(name)
    with gzip.open(pa,'rt')as f:S,r=load(f);native=tuple(read(l)for l in f)
    d=S[0]//2;assert S==(2*d,2*d,2*d+1) and 1<=width<=2*d
    perm=(2,1,0);shape,U=permute((S,native),perm);af,bf,cf=(0,1,2);a,b,c=shape
    if row<0:row=a-1
    J=tuple(range(startcol,startcol+width));assert 0<=startcol<=J[-1]<c
    A=json.loads(pa.with_name(pa.name.removesuffix('.txt.gz')+'-tags.json').read_text())
    K=defaultdict(list);long=((2*d,1),);T=set()
    for i,(tag,ij,slot)in enumerate(A):
        if tag!='column' or not ((slot==1 and ij[0]<d)or(slot==4 and ij[0]>0)):continue
        X,Y=factor(U[i][1][2],a);assert Y==long
        K[X].append(i);T.add((slot,ij[0]))
    assert len(T)==len(K)==2*d and all(len(V)==d for V in K.values())
    H=Echelon();assert all(H.add(V)for V in K)
    W=tuple(sorted(K,key=lambda q:(len(q),q)))
    R0=tuple(W[i]for i in candidates)if candidates is not None else W[:width]
    assert len(R0)==len(set(R0))==width
    expected=[i for V in R0 for i in K[V]]
    if rref:R0=rref_span(R0)
    LA,LAinv,dL=basis(a,(row,),(long,))
    RC,RCinv,dR=basis(c,J,R0)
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
                    if v==row and u in J:continue
                    R[u*a+v]+=p*q*z
        return normalize(R)
    D=[];gone=[]
    for j,(w,V)in enumerate(U):
        x,C=FC(V[cf])
        if not x:gone.append(j);continue
        v,A=FA(V[af]);z,B=FB(V[bf]);assert v and z
        D.append((w*v*z*x,(tuple(A),tuple(B),tuple(C))))
    assert set(expected)<=set(gone) and len(D)<=r-d*width
    name='x'.join(map(str,shape))+f"_m{len(D)}_Q_B-strong-row-band-hole-{row}-{startcol}-{width}{'-rref' if rref else ''}.txt.gz";h=hashlib.sha256()
    with open(HERE/(name+'.part'),'wb')as phys,gzip.GzipFile(filename='',fileobj=phys,mode='wb',mtime=0)as w:
        def put(q):h.update(q);w.write(q)
        class Sink:
            def write(self,q):put(q)
        O=Sink()
        put(f'FMMQ1 {a} {b} {c} {len(D)}\n'.encode())
        for u,v in D:write(O,u,v)
    (HERE/(name+'.part')).replace(HERE/name)
    doc=dict(source=pa.name,source_shape=S,shape=shape,axis_perm_to_source=perm,source_rank=r,rank=len(D),absent_rows=[row],absent_columns=list(J),omitted_source_terms=gone,rank_one_row_vector=long,column_span=[[(j,int(v)if v==int(v)else str(v))for j,v in W]for W in R0],guaranteed_saving=d*width,L=[[str(u)for u in x]for x in LA],R=[[str(u)for u in x]for x in RC],det=[str(dL),str(dR)],archive=name,sha256_uncompressed=h.hexdigest(),seconds=time.monotonic()-t0,scope='not a full matrix multiplication leaf. One output row is absent in specified columns.')
    (HERE/(name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(doc,indent=2)+'\n');print({k:v for k,v in doc.items()if k not in ('L','R','column_span','omitted_source_terms')},flush=True)
if __name__=='__main__':run(sys.argv[1],*map(int,[x for x in sys.argv[2:]if not x.startswith('--')]),rref='--rref' in sys.argv,candidates=next((tuple(map(int,x[7:].split(',')))for x in sys.argv if x.startswith('--pick=')),None))
