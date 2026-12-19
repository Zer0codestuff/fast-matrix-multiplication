"""E35 exact projection on two incident factor legs sharing one long-axis row."""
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
def run(name,wa,wc,sa=0,sc=0):
    t0=time.monotonic();pa=Path(name)
    with gzip.open(pa,'rt')as f:S,r=load(f);native=tuple(read(l)for l in f)
    d=S[0]//2;assert S==(2*d,2*d,2*d+1) and 1<=wa<=2*d and 1<=wc<=2*d
    perm=(2,0,1);shape,U=permute((S,native),perm);a,b,c=shape;row=a-1
    Ja=tuple(range(sa,sa+wa));Jc=tuple(range(sc,sc+wc));assert 0<=sa<=Ja[-1]<b and 0<=sc<=Jc[-1]<c
    A=json.loads(pa.with_name(pa.name.removesuffix('.txt.gz')+'-tags.json').read_text())
    K=defaultdict(list);Ti={};long=((2*d,1),);T=set()
    for i,(tag,ij,slot)in enumerate(A):
        Ti[tag,tuple(ij),slot]=i
        if tag!='column' or not ((slot==1 and ij[0]<d)or(slot==4 and ij[0]>0)):continue
        X,Y=factor(U[i][1][0],b);assert X==long
        K[Y].append(i);T.add((slot,ij[0]))
    assert len(T)==len(K)==2*d and all(len(V)==d for V in K.values())
    H=Echelon();assert all(H.add(V)for V in K)
    R0=tuple(sorted(K,key=lambda q:(len(q),q))[:wa]);expectedA=[i for V in R0 for i in K[V]]
    keys=[('edge',(i,0),s)for i in range(1,d)for s in (8,11)]+[('vert',(0,),s)for s in (0,5)]+[('boundary',(0,),26)]
    C0=[];g=((0,1),(d-1,1),(2*d,1))
    for k in keys:
        i=Ti[k];u,v=factor(U[i][1][2],a);assert v==g
        C0.append((u,i))
    if wc>=d:
        R1=tuple(((i,1),)for i in range(d));expectedC=[i for u,i in C0];assert all(0<=j<d for u,i in C0 for j,z in u)
    else:
        R1=tuple(((i,1),)for i in range(wc));expectedC=[i for u,i in C0 if all(0<=j<wc for j,z in u)];assert len(expectedC)>=2*wc
    assert not set(expectedA)&set(expectedC)
    LA,LAinv,dL=basis(a,(row,),(g,))
    RB,RBinv,dB=basis(b,Ja,R0)
    RC,RCinv,dC=basis(c,Jc[:len(R1)],R1)
    def dr(R):return [tuple((j,v)for j,v in enumerate(W)if v)for W in R]
    P0,P1,P2=map(dr,(LA,RB,RC));Q0,Q1,Q2=map(dr,(zip(*LAinv),zip(*RBinv),zip(*RCinv)))
    @cache
    def linear(leg,Z):
        S=(P0,P1,Q2)[leg];T=(Q1,P2,Q0)[leg];n=shape[(leg+1)%3]
        V=defaultdict(F)
        for h,z in Z:
            ii,jj=divmod(h,n)
            for i,x in S[ii]:
                for j,y in T[jj]:
                    if (leg==0 and i==row and j in Ja)or(leg==2 and j==row and i in Jc):continue
                    V[i*n+j]+=x*y*z
        return normalize(V)
    D=[];gone=[]
    for i,(w,W) in enumerate(U):
        H0,G=zip(*(linear(j,Z)for j,Z in enumerate(W)),strict=True)
        if not all(H0):gone.append(i);continue
        u,v,z=H0;D.append((w*u*v*z,tuple(tuple(T)for T in G)))
    assert set(expectedA+expectedC)<=set(gone)
    n=len(D);h=hashlib.sha256();fn=f'{a}x{b}x{c}_m{n}_Q_B-dual-incident-band-{row}-A{sa}-{wa}-C{sc}-{wc}.txt.gz'
    with open(HERE/(fn+'.part'),'wb')as phys,gzip.GzipFile(filename='',fileobj=phys,mode='wb',mtime=0)as w:
        def put(q):h.update(q);w.write(q)
        class Sink:
            def write(self,q):put(q)
        O=Sink()
        put(f'FMMQ1 {a} {b} {c} {len(D)}\n'.encode())
        for u,v in D:write(O,u,v)
    (HERE/(fn+'.part')).replace(HERE/fn)
    doc=dict(source=pa.name,source_rank=r,shape=shape,axis_perm_to_source=perm,rank=n,A_absent_columns=Ja,C_absent_columns=Jc,row=row,L=LA,in_axis_basis=RB,out_axis_basis=RC,det=[str(dL),str(dB),str(dC)],input_terms=expectedA,output_terms=expectedC,omitted_source_terms=gone,archive=fn,sha256_uncompressed=h.hexdigest(),seconds=time.monotonic()-t0)
    (HERE/(fn.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(doc,indent=2,default=str)+'\n');print({k:v for k,v in doc.items()if k not in ('L','in_axis_basis','out_axis_basis','input_terms','output_terms','omitted_source_terms')},flush=True)
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
