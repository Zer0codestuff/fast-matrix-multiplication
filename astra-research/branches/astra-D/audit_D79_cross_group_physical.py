"""Reconstruct outer map independently; emit integral leaf audit or replay every F42 physical row in native block order."""
import gzip,hashlib,time,json,sys
from itertools import product,accumulate,permutations
from fractions import Fraction as F
from collections import Counter,defaultdict
from pathlib import Path
from math import gcd
import numpy as np
from sympy import Matrix
from audit_D79_integral_cross_group_price import D,E,J,S,Q,r,At,A,B,C,A0,B0,High,T
from audit_D69_integral_compact_channel_factorization import basis
from audit_D43_materialize_dyadic_6d_witness import save,orient
from audit_D57_materialize_missing_axis_shear import emit
from audit_D51_materialize_integral import dense,pbase
from audit_D57_common_group_missing_axis_two_shears import exact

ROOT=D.parents[2]
ZF=[pbase/'Z',pbase/'ZT',pbase/'serendipitous_base',pbase.parent/'known/avivorly',pbase.parent/'known/alpha_tensor']
GC=[A,B,C];GI=[a.inv()for a in GC]
def sparse(M):return {p:int(v)for p in product(range(M.rows),range(M.cols)) if (v:=M[p])}
N=[]
for U in T:
 w=next(v for p,v in sorted(U[0].items()) if v)
 Z=[GI[j]*Matrix(Q[j],Q[(j+1)%3],lambda a,b:U[j].get((a,b),0))*GC[(j+1)%3]for j in range(3)]
 N.append((w,*Z))
assert all(a.q==1 for G in [*GC,*GI]for a in G)
LOW=exact(tuple(tuple(sparse(z)for z in Nt[1:]) for Nt in N))
assert LOW==3136

def blocks(g,H,q,use_given,h=1):
    a,b,c=H;assert c==2*q+h*S['new_ranks'][g]
    Y=(A0*At[g]*B);R=[(Y,0,0,a,b)];P=[];V=[]
    for p,u in enumerate(J['groups'][g]):
        t,Z,Y0,W=N[u];assert Z/t==Y
        P.append((Y0,0,p*q,b,q));V.append((t*W,p*q,0,q,a))
    d=(c-2*q)//h
    if d:
        U0,V0=(Matrix(z)for z in S['factorization'][g])if use_given else basis(High[g])
        assert U0*V0==High[g]
        for x in range(d):
            L=B0*Matrix(4,r,lambda i,j:U0[i*r+j,x]);R0=Matrix(r,2,lambda i,j:V0[x,2*i+j])*A
            for s in range(h):
                j=2*q+d*s+x;P.append((L,0,j,b,1));V.append((R0,j,0,1,a))
    return R,P,V

def contributions(g,W,H,q,given,h=1):
    ans=[[] for _ in range(3)];Off=[list(accumulate((0,*x)))for x in W];sz=tuple(Off[j][-1]for j in range(3))
    for j,L in enumerate(blocks(g,H,q,given,h)):
        jj=(j+1)%3
        for M,x,y,dx,dy in L:
            for a,b in product(range(M.rows),range(M.cols)):
                if not (v:=M[a,b]):continue
                d=S['new_ranks'][g]
                u=q+(x-2*q)//d if j==2 and x>=2*q else 0
                w=q+(y-2*q)//d if jj==2 and y>=2*q else 0
                l=min(dx,W[j][a]-u);m=min(dy,W[jj][b]-w)
                if l<=0 or m<=0:continue
                assert v.q==1
                ans[j].append((x,y,l,m,Off[j][a]+u,Off[jj][b]+w,int(v)))
    return sz,ans

def zmapping(g,W,H,q):
    sz,C=contributions(g,W,H,q,False);M=[]
    for j,L in enumerate(C):
        k=(j+1)%3;v=[[]for _ in range(H[j]*H[k])]
        for x,y,n,m,a,b,c in L:
            for s,t in product(range(n),range(m)):v[(x+s)*H[k]+y+t].append(((a+s)*sz[k]+b+t,c))
        M.append(v)
    return sz,M

def build(W):
    ideas=json.loads((D/'audit_D79_integral_cross_group_price_result.json').read_text())['cases'];j0=next(x for x in ideas if tuple(x['orientation'])==W)
    a,b,w=W[0]//2,W[1]//4,W[2];q=w//7;part=[[a]*2,[b]*4,[q+1]*r+[q]*(7-r)];assert tuple(map(sum,part))==W
    leaves={};meta=[]
    for h,k,n in j0['leaf_histogram']:
        pat='x'.join(map(str,sorted(h)))+f'_m{n}_*.json'
        pp=next(p for base in ZF for p in sorted(base.glob(pat)));R=orient(dense(pp),tuple(h));assert len(R[1])==n;leaves[tuple(h)]=R[1];meta.append(dict(shape=h,provenance=str(pp.relative_to(ROOT)),sha256=hashlib.sha256(pp.read_bytes()).hexdigest(),rank=n,copies=k))
    Y=[]
    for g,d in enumerate(S['new_ranks']):
        H=(a,b,2*q+d);Z,M=zmapping(g,part,H,q);assert Z==W
        Y.extend(emit(leaves[H],M,True))
    assert 0<len(Y)<=j0['rank'] and all(w.denominator==1 for w,V in Y)
    stem='x'.join(map(str,W))+f'_m{len(Y)}_Z_D79-cross-group'
    sha=save(D/(stem+'.txt.gz'),W,len(Y),Y)
    info=dict(**j0,active=len(Y),leaves=meta,artifact=stem+'.txt.gz',outer_det=[str(M.det())for M in GC],sha256_uncompressed=sha,exact_outer_coefficients=LOW,modified_high_coefficients=8*20*10,integer_Hermite_factorization=True)
    (D/(stem+'-certificate.json')).write_text(json.dumps(info,indent=2)+'\n');print(info,flush=True)

def parse(row,S,wide=False):
    a=np.asarray([int(v)for v in row.split()],dtype=object) if wide else np.fromstring(row.decode('ascii'),sep=' ',dtype=np.int64);w=F(int(a[0]),int(a[1]));n=2;U=[]
    for j in range(3):
        k=int(a[n]);assert k>0;v=a[n+1:n+2*k+1].reshape((k,2));assert len(v)==k and int(v[-1,0])<S[j]*S[(j+1)%3] and v[:,1].all()and(np.diff(v[:,0])>0).all()
        U.append((np.asarray(v[:,0],dtype=np.int64),v[:,1]));n+=1+2*k
    assert len(a)==n
    return w,U

def readpath(path,H,sha,wide=False):
    hh=hashlib.sha256();W=[]
    with gzip.open(path,'rb')as f:
        l=f.readline();hh.update(l);H0=tuple(map(int,l.split()[1:4]));n=int(l.split()[-1]);X=[np.zeros((n,H0[j]*H0[(j+1)%3]),dtype=object if wide else np.int64)for j in range(3)]
        for i,row in enumerate(f):
            hh.update(row);w,U=parse(row,H0,wide);W.append(w)
            for x,(ii,v) in zip(X,U,strict=True):x[i,ii]=v
    assert len(W)==n and hh.hexdigest()==sha
    Y=[x.reshape((n,H0[j],H0[(j+1)%3]))for j,x in enumerate(X)];p=next(p for p in permutations(range(3))if tuple(H0[j]for j in p)==H)
    Z=[Y[j]if (j+1)%3==k else Y[k].transpose((0,2,1)) for j,k in zip(p,p[1:]+p[:1],strict=True)]
    return W,Z

def verify(P):
    K=json.loads(P.with_name(P.name.removesuffix('.txt.gz')+'-certificate.json').read_text());assert K['basis']==S['basis'] and K['changes']==S['changes']
    h=hashlib.sha256();bags={};M=tuple(K['shape']);q=M[-1]//7;stride=1;part=J['widths'];t=time.monotonic();n=z0=0;ledger=[]
    if 'params'in K:
        a,x,y,q,stride=K['params'];part=[[a,a],[y,y,x,x],[q+stride]*r+[q]*(7-r)]
    elif 'widths'in K:part=K['widths'];q,stride=K['q']
    assert tuple(map(sum,part))==M
    with gzip.open(P,'rb')as f:
        l=f.readline();h.update(l);assert l.decode().split()==['FMMQ1',*map(str,(*M,K['rank']))]
        for i,(g,x)in enumerate(zip(J['groups'],K['groups'],strict=True)):
            assert g==x['group'] and S['new_ranks'][i]==x['high_rank']
            H=tuple(x['shape']);SZ,C=contributions(i,part,H,q,True,stride);assert SZ==M
            wide=any(k in x['source']for k in ('_m674_','_m5811_'))
            k=(H,x['source'],x['sha256_leaf'])
            if k not in bags:bags[k]=readpath(ROOT/x['source'],H,x['sha256_leaf'],wide)
            W,B=bags[k];assert len(W)==x['nominal']
            if not wide:
                for G,L in zip(B,C,strict=True):assert max(abs(int(G.min())),abs(int(G.max())))*sum(abs(v[-1])for v in L)<1<<63
            cc=zz=0
            for b0 in range(0,len(W),32):
                b1=min(len(W),b0+32);out=[]
                for j,L in enumerate(C):
                    jj=(j+1)%3;X=np.zeros((b1-b0,M[j],M[jj]),dtype=object if wide else np.int64)
                    for a,b,w0,w1,x0,y0,v in L:X[:,x0:x0+w0,y0:y0+w1]+=v*B[j][b0:b1,a:a+w0,b:b+w1]
                    out.append(X.reshape((b1-b0,-1)))
                for a in range(b1-b0):
                    idx=[np.flatnonzero(Y[a])for Y in out]
                    if any(len(z)==0 for z in idx):zz+=1;continue
                    l=f.readline();assert l;h.update(l);w,F0=parse(l,M,wide);ratio=1
                    for y,I,(kN,cN) in zip(out,idx,F0,strict=True):
                        assert np.array_equal(kN,I),(g,H,b0+a)
                        p,v=int(y[a,I[0]]),int(cN[0]);d,e=divmod(p,v);assert e==0 and (wide or max(-int(cN.min()),int(cN.max()))*abs(d)<1<<63)
                        assert np.array_equal(y[a,I],cN*d);ratio*=d
                    assert w==W[b0+a]*ratio;cc+=1
            assert cc==x['count'] and zz==x['zero_substitutions'];n+=cc;z0+=zz;ledger.append(dict(group=g,shape=H,active=cc,skipped_zero=zz));print(i,g,n,z0,time.monotonic()-t,flush=True)
        assert f.read(1)==b''
    assert (n,z0,h.hexdigest())==(K['rank'],K['extra_structural_zero_terms'],K['sha256_uncompressed'])
    O=dict(shape=M,active=n,structural_zero=z0,physical_coeff_factors_and_weights_exact=n,outer=LOW,redistributed_high_coefficients=1600,distinct_pinned_leaf_archives=len(set(k[2]for k in bags)),archive_sha256=h.hexdigest(),groups=ledger,seconds=time.monotonic()-t)
    tag='E_F46' if 'params'in K else 'E_F42' if 'axes'not in K else P.name.replace('.txt.gz','');
    (D/('audit_'+tag+'_cross_group_physical_result.json')).write_text(json.dumps(O,indent=2)+'\n');print(O,flush=True)

if __name__=='__main__':
    for s in sys.argv[1:]:
        if s.endswith('.txt.gz'):verify(Path(s))
        else:build(tuple(map(int,s.split(','))))
