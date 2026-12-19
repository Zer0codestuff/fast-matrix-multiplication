"""Local exact pair-span reductions beyond single-common-leg aggregation."""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
from fractions import Fraction as F
import gzip,sys,json,time,hashlib
from install_E51_column_aggregate import load,read,normalize,norm,write
from compress_projected_common_leg import one
HERE=Path(__file__).resolve().parent
P=65521

def pair(V,k,mod=None):
 a=(k+1)%3;b=(k+2)%3;n=max((j for j,z in V[b]),default=0)
 if mod:return {(i,j):x*y%mod for i,x in V[a]for j,y in V[b]if x*y%mod}
 return {(i,j):x*y for i,x in V[a]for j,y in V[b]}

def modular(L):
 B=[];D={};C=[];h=[]
 for t,W in enumerate(L):
    pulse={k:z%P for k,z in W.items()if z%P};c={}
    for i,(V,R)in sorted(D.items()):
        x=pulse.get(i,0)
        if not x:continue
        for k,z in V.items():
            v=(pulse.get(k,0)-x*z)%P
            if v:pulse[k]=v
            else:pulse.pop(k,None)
        for k,z in R.items():c[k]=(c.get(k,0)+x*z)%P
    if not pulse:C.append(t);continue
    i=min(pulse);q=pow(pulse[i],-1,P);j=len(B);B.append(t);h.append(i)
    Q={k:(-q*z)%P for k,z in c.items()if z};Q[j]=q;D[i]=({k:q*z%P for k,z in pulse.items()},Q)
 return B,h,C

def lift(L,cols,keys,target):
 n=len(cols);A=[[F(L[j].get(i,0))for j in cols]+[F(L[target].get(i,0))]for i in keys]
 for k in range(n):
    j=next(j for j in range(k,n)if A[j][k]);A[j],A[k]=A[k],A[j];v=A[k][k];A[k]=[x/v for x in A[k]]
    for j in range(n):
        if j==k or not A[j][k]:continue
        x=A[j][k];A[j]=[a-x*b for a,b in zip(A[j],A[k],strict=True)]
 C=[row[-1]for row in A];R={}
 for j,x in zip(cols,C,strict=True):
    if not x:continue
    for i,d in L[j].items():R[i]=R.get(i,0)+x*d
 if {i:v for i,v in R.items()if v}==L[target]:return tuple((j,x)for j,x in zip(cols,C,strict=True)if x)
 return None

def compress(U,I,rounds=3):
 for z in range(rounds):
    r=len(U)
    for k in range(3):
        H=defaultdict(list)
        for i,(w,W)in enumerate(U):
            a,f=norm(W[k]);V=list(W);V[k]=a;H[a].append((i,(w*f,tuple(V))))
        new={};skip=set()
        for G in H.values():
            if len(G)<2:continue
            v=one([q for h,q in G],k)
            if v is None:continue
            ids=[h for h,q in G];T=tuple(sorted(set(t for i in ids for t in I[i])));new[ids[0]]=v,T;skip.update(ids)
        P=[];Q=[]
        for j,t in enumerate(U):
            if j not in skip:P.append(t);Q.append(I[j])
            elif j in new:
                u,v=new[j];P.extend(u);Q.extend(v for y in u)
        U,I=P,Q
    if r==len(U):break
 return U,I

def install(U,I,raw,mode,apply):
 R=[];tests=[];P0=U
 for k in range(3):
    Z=defaultdict(list)
    for i,V in enumerate(I):
        G=[raw[j]for j in V];h={q[1][0]for q in G if q[0]=='column'}
        if len(h)!=1 or any(q[0]!='column'for q in G):continue
        h=next(iter(h));j=0 if mode=='all_axes' else min(q[2]for q in G)%3
        Z[h,j].append(i)
    Keep=set(range(len(U)));A=list(U);T=dict(leg=k,groups=len(Z),modular_deficiencies=0,lifted=0)
    for (h,j),V in sorted(Z.items()):
        V=[u for u in V if u in Keep];
        if len(V)<2:continue
        L=[pair(A[i][1],k)for i in V];B,g,C=modular(L)
        if not C:continue
        T['modular_deficiencies']+=len(C);panel=[]
        for q in C:
            W=lift(L,B,g,q)
            if W is None:continue
            panel.append((V[q],tuple((V[j],c)for j,c in W)));T['lifted']+=1
        if not panel:continue
        R.append(dict(free_leg=k,column=h,slot_type=j,terms=len(V),modular_rank=len(B),relations=[(u,[[v,str(c)]for v,c in W])for u,W in panel],source_tag_lineages=[[raw[i]for i in I[v]]for v in V]))
        if not apply:continue
        Bdict={}
        for i,W in panel:
            wi,Gi=A[i];Keep.remove(i)
            for j,c in W:
                wj,Gj=A[j]
                S=Bdict.setdefault(j,{idx:wj*v for idx,v in Gj[k]})
                for x,v in Gi[k]:S[x]=S.get(x,0)+c*wi*v
        for j,S in Bdict.items():
            w,H=normalize(S)
            if not w:Keep.remove(j);continue
            F0=list(A[j][1]);F0[k]=tuple(H);A[j]=(w,tuple(F0))
    if apply:U=[t for j,t in enumerate(A)if j in Keep];I=[t for j,t in enumerate(I)if j in Keep]
    tests.append(T)
 return U,I,R,tests

def run(cert,mode='all_axes',apply=False):
 t0=time.monotonic();J=json.loads(Path(cert).read_text());root=Path(J['source']);tag=root.name.removesuffix('.txt.gz')+'-tags.json';raw=json.loads(next(a for a in (Path(tag),Path('../astra-E')/tag)if a.is_file()).read_text());drop=set(J['dropped']);I=[(i,)for i in range(J['source_rank'])if i not in drop]
 with gzip.open(J['archive'],'rt')as f:S,r=load(f);U=list(map(read,f));assert r==len(I)==len(U)
 U,I=compress(U,I);q=len(U);U,I,R,controls=install(U,I,raw,mode,apply)
 Out=dict(source=J['archive'],source_rank=r,rank_after_common=q,rank_after_packet_pair=len(U),mode=mode,applied=apply,tests=controls,relations=R,seconds=time.monotonic()-t0,scope='column-tag local group pair kernels; independent exact coefficient lift, no broad optimality')
 if len(U)<q:
    f=HERE/('x'.join(map(str,S))+f'_m{len(U)}_Q_B-column-local-pair-from{r}.txt.gz');h=hashlib.sha256()
    with gzip.GzipFile(filename=str(f),mode='wb',mtime=0,compresslevel=3)as z:
        def put(q):h.update(q);z.write(q)
        class Sink:
            def write(self,q):put(q)
        put(f'FMMQ1 {" ".join(map(str,S))} {len(U)}\n'.encode())
        for w,G in U:write(Sink(),w,G)
    Out.update(archive=f.name,sha256_uncompressed=h.hexdigest())
 f=HERE/(J['archive'].removesuffix('.txt.gz')+f'-local-column-pair-kernels-{mode}.json');f.write_text(json.dumps(Out,indent=2)+'\n');print({k:v if k!='relations'else [(u['free_leg'],u['column'],u['terms'],len(u['relations']))for u in v]for k,v in Out.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],mode='slot_mod'if '--slot-mod' in sys.argv else 'all_axes',apply='--apply' in sys.argv)
