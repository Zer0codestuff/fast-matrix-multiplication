"""Exact flat Winograd/Strassen composition from the one-defect frontier inventory."""
from pathlib import Path
from itertools import product,accumulate
from fractions import Fraction as F
from collections import defaultdict
from math import gcd
import gzip,json,hashlib,sys,time
from install_E51_column_aggregate import load,read,write
from replay_E51_coupled_51x62x62 import RULES,winograd_certificate
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from compose_E20_exact_rectangular import permute
from F04_materialize_grouped_outer import from_file,put

def run(D,hierarchy=False):
    tick=time.monotonic();J=next(W for W in json.loads((HERE/'B-E35-ONE-DEFECT-EXACT-LEAF-INVENTORY.json').read_text())if tuple(W['shape'])==D)
    if J['missing']:
        resolved={((38,39,39),24436):HERE/'38x39x39_m24436_Q_odd_LITA_successive_defect_fill.txt.gz',
                  ((33,39,39),23603):HERE/'33x39x39_m23603_Q_B-E51-synthetic-C-ghost-3-final-structured.txt.gz'}
        for U in J['other']:
            Q=resolved.get((tuple(sorted(U[0])),U[1]))
            if not U[2] and Q is not None and Q.exists():U[2].append(str(Q))
    assert all(U[2]for U in J['other'])

    if J['outer']=='Strassen':T=RULES
    else:assert J['outer']=='Winograd';T=winograd_certificate()['outer_signs']
    T=[(a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T]
    B=defaultdict(int)
    for W in T:
        for i,j,k in product(range(4),repeat=3):B[i,j,k]+=W[0][i]*W[1][j]*W[2][k]
    target={(i*2+j,j*2+k,k*2+i):1 for i,j,k in product(range(2),repeat=3)}
    assert {q:z for q,z in B.items()if z}==target
    T=[tuple(tuple((i//2,i%2,v)for i,v in enumerate(R)if v)for R in W)for W in T]
    widths=J['widths'];pref=[list(accumulate((0,*U)))for U in widths];assert tuple(map(sum,widths))==D
    ex=[tuple(min(max(widths[j][a]for a,b,v in O[j]),max(widths[j][b]for a,b,v in O[(j+2)%3]))for j in range(3))for O in T]
    omitted={W['j']:W for W in J['repairs']};normals=iter(J['other']);n=J['new'];sizes=[];cache={}
    def stages():
        for j,(O,K) in enumerate(zip(T,ex,strict=True)):
            Maps=[]
            for leg in range(3):
                k=(leg+1)%3;Z=[]
                for x,y in product(range(K[leg]),range(K[k])):
                    Z.append(tuple(((pref[leg][u]+x)*D[k]+pref[k][v]+y,w)for u,v,w in O[leg]if x<widths[leg][u] and y<widths[k][v]))
                Maps.append(Z)
            hole={}
            if j in omitted:
                R=omitted[j];assert tuple(R['leaf'])==K
                source_order=R['axis_to_native'];S=tuple(K[i]for i in source_order);perm=tuple(source_order.index(i)for i in range(3))
                wb,wc=R['high_mask_widths'];r=R['rank']
                p='x'.join(map(str,S))+f'_m{r}_Q_B-E35-one-defect-dual-cohort-B{wb}-C{wc}-tail'
                leaf=HERE/(p+'.txt.gz');Z=json.loads((HERE/(p+'-certificate.json')).read_text());chk=json.loads((HERE/(p+'.verify.log')).read_text())
                assert chk['rank']==r and chk['violations']==0
                for k,idx in ((1,Z['B_holes']),(2,Z['C_holes'])):
                    v=(k+1)%3;i,j0=source_order[k],source_order[v]
                    if j0==(i+1)%3:
                        h=i;g=[x for x in idx] # same factor dims
                    else:
                        assert i==(j0+1)%3;h=j0;g=[(u%S[v])*S[k]+u//S[v]for u in idx]
                    assert all(not Maps[h][u]for u in g)
                    if g:hole[h]=g
                with gzip.open(leaf,'rt')as z:h,m=load(z);V=list(map(read,z))
                assert h==S and m==len(V)==r
                H,V=permute((S,V),perm);assert H==K
                assert all(not any(u in idx for u,v in G[k])for w,G in V for k,idx in hole.items())
            else:
                S,r,files=next(normals);assert tuple(S)==K and files
                leaf=Path(files[0])
                if (leaf,K)not in cache:
                    H,V=from_file(leaf,K);assert H==K and len(V)==r
                    cache[leaf,K]=V
                V=cache[leaf,K]
            yield j,K,Maps,V,leaf,hole,r
    def rows():
        for j,K,Maps,V,leaf,hole,r in stages():
            kept=0
            for w,G in V:
                W0=[]
                for ax,H in enumerate(G):
                    F0=defaultdict(int);S=Maps[ax]
                    for u,x in H:
                        for i,y in S[u]:F0[i]+=x*y
                    L0=sorted((u,x)for u,x in F0.items()if x)
                    if not L0:break
                    g=gcd(*(x for u,x in L0));w*=g;W0.append([(u,x//g)for u,x in L0]if g!=1 else L0)
                if len(W0)==3:kept+=1;yield w,W0
            assert kept==len(V)==r,(j,K,kept,len(V),r)
            sizes.append(dict(id=j,shape=K,count=kept,source=str(leaf),source_sha256=hashlib.sha256(gzip.open(leaf,'rb').read()).hexdigest(),holes=hole))
    if hierarchy:
        import numpy as np
        from scipy.sparse import csr_matrix
        rng=np.random.default_rng(535683+sum(D));P=65521;m,k,n0=D;trials=3
        U=[rng.integers(0,P,size=(m*k,4),dtype=np.int64)for i in range(trials)]
        V=[rng.integers(0,P,size=(k*n0,4),dtype=np.int64)for i in range(trials)]
        target=[]
        for i in range(trials):
            U[i][0]=[0,1,0,0];V[i][0]=[0,0,1,0]
            A=U[i].reshape(m,k,2,2).transpose(0,2,1,3).reshape(m*2,k*2)
            B=V[i].reshape(k,n0,2,2).transpose(0,2,1,3).reshape(k*2,n0*2)
            target.append(((A@B)%P).reshape(m,2,n0,2).transpose(2,0,1,3).reshape(m*n0,4))
        S=[np.zeros_like(K)for K in target]
        def mat(L,N):
            rr=[];cc=[];a=[]
            for i,V in enumerate(L):
                for j,v in V:
                    f=F(v);a.append(f.numerator*pow(f.denominator,-1,P)%P);rr.append(i);cc.append(j)
            return csr_matrix((a,(rr,cc)),shape=(len(L),N),dtype=np.int64)
        for j,K,M,H,leaf,hole,r in stages():
            a,b,c=K
            tensor=[mat([g[k]for w,g in H],K[k]*K[(k+1)%3])for k in range(3)]
            outer=[mat(M[k],D[k]*D[(k+1)%3])for k in range(3)]
            weights=np.array([w.numerator*pow(w.denominator,-1,P)%P for w,g in H],dtype=np.int64)
            for i in range(trials):
                X=(tensor[0]@((outer[0]@U[i])%P))%P
                Y=(tensor[1]@((outer[1]@V[i])%P))%P
                Z=np.einsum('iab,ibc->iac',X.reshape(-1,2,2),Y.reshape(-1,2,2),dtype=np.int64).reshape(-1,4)%P
                Z=Z*weights[:,None]%P
                S[i]=(S[i]+outer[2].T@((tensor[2].T@Z)%P))%P
            sha=hashlib.sha256(gzip.open(leaf,'rb').read()).hexdigest()
            verified_log=leaf.with_name(leaf.name.removesuffix('.txt.gz')+'.verify.log')
            verified=json.loads(verified_log.read_text())if verified_log.exists() and verified_log.stat().st_size else None
            sizes.append(dict(id=j,shape=K,count=r,source=str(leaf),source_sha256=sha,holes=hole,verified_log=verified))
            print('noncommuting applications',j+1,round(time.monotonic()-tick,2),flush=True)
        assert all(np.array_equal(a,b)for a,b in zip(target,S,strict=True))
        assert sum(q['count']for q in sizes)==n
        info=dict(shape=D,rank=n,prior=J['old'],saving=J['gain'],widths=widths,source=J['outer'],leaves=sizes,outer_exact_entries=len(B),noncommutative_prime=P,noncommutative_block_checks=trials,noncommutative_entries=m*n0*trials,seconds=time.monotonic()-tick)
        (HERE/('x'.join(map(str,D))+f'_m{n}_Q_B-E35-one-defect-outer-band-hierarchy.json')).write_text(json.dumps(info,indent=2)+'\n')
        print({k:v for k,v in info.items()if k!='leaves'},flush=True);return
    f='x'.join(map(str,D))+f'_m{n}_Q_B-E35-one-defect-outer-band.txt.gz'
    out=HERE/f;tmp=out.with_suffix('.gz.part');sha=put(tmp,D,n,rows())
    assert sum(q['count']for q in sizes)==n
    tmp.replace(out)
    info=dict(shape=D,rank=n,prior=J['old'],saving=J['gain'],widths=widths,source=J['outer'],leaves=sizes,outer_exact_entries=len(B),sha256_uncompressed=sha,archive=f,seconds=time.monotonic()-tick)
    (HERE/(f.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(info,indent=2)+'\n');print({k:v for k,v in info.items()if k!='leaves'},flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1:4])),hierarchy="--hierarchy" in sys.argv)
