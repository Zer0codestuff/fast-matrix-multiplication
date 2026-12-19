"""Independent raw-direction and both simultaneous-mask certificate replay for B E51."""
import json,gzip,hashlib,time,sys
from collections import Counter,defaultdict
from sympy import Matrix,zeros
from fractions import Fraction as F
from audit_B_E35_strong_row_band_layout import D,B,read
def stem(path):
    return path.name.removesuffix('.txt.gz')
def normalize(X):
    t=next((x for x in X if x),0)
    return tuple(F(x,t)for x in X)if t else None
def check(P):
    K=json.loads(P.read_text());source=B/K['source'];Q,T,hs=read(source);r=Q[1]//2;L=r-1;D0=r;X=2*r;N=Q[0];b0=N
    meta=json.loads(source.with_name(stem(source)+'-certificate.json').read_text());tags=json.loads(source.with_name(stem(source)+'-tags.json').read_text());assert len(tags)==len(T) and hs==meta['sha256_uncompressed'];cut=set(meta['cutset']);k=len(cut);assert b0==2*r-k
    Cz={};Bz={};raw=[defaultdict(list),defaultdict(list)];rawtags=[set(),set()]
    for i,((w,V),tag)in enumerate(zip(T,tags,strict=True)):
        for j in (1,2):
            R=V[j];m=Q[(j+1)%3]
            if any(row!=X for row,col in R):continue
            u=normalize([R.get((X,a),0)for a in range(m)]);assert u and tag[0]=='column'
            a,b=tag[1];t=tag[2];assert t in ((2,5)if j==1 else(1,4))
            raw[j-1][u].append(i);rawtags[j-1].add((a,b,t))
            if j==2:
                p=Cz.setdefault((a,t),u);assert p==u
    h=next(a for a in cut if (a,1)not in Cz);assert len(raw[0])==2*r+1 and all(len(O)==r-k for O in raw[0].values());assert Matrix(list(raw[0])).rank()==2*r+1
    e=lambda i:tuple(int(j==i)for j in range(N));el={a:e(r+j)for j,a in enumerate(i for i in range(r)if i not in cut)}
    av={i:tuple(x-y for x,y in zip(e(i)if i<L else (0,)*N,e(h),strict=True))for i in range(r)};av[D0]=tuple(x+y for x,y in zip(e(h),e(L),strict=True));A=tuple(range(r))+ (D0,)
    bv={i:tuple(x-y for x,y in zip(av[i],el.get(i,(0,)*N),strict=True))for i in range(L)}
    bv[L]=tuple(av[L][j]+sum(el[i][j]for i in el if i<L)-el[L][j]for j in range(N));bv[D0]=tuple((r-2)*x+y for x,y in zip(av[D0],el[L],strict=True))
    for j in A:
        for t,V in [(1,av),(4,bv)]:
            if j==h or (j==0 and t==4):
                if (j,t) not in Cz:continue
            assert Cz[j,t]==normalize(V[j]),(j,t,Cz.get((j,t)),normalize(V[j]))
    c0=Counter({normalize(v):r-(i==1) for i,v in av.items()if i!=h});b0=Counter()
    for i,v in bv.items():
        z=normalize(v)
        if z is not None:b0[z]+=1 if i in cut else r
    expect=c0+b0
    assert {u:len(v)for u,v in raw[1].items()}==expect
    assert len(expect)==N+1 and Matrix(list(expect)).rank()==N
    assert all(sum(bv[i][j]-av[i][j]for i in range(r)if i not in cut)+bv[D0][j]-(r-2)*av[D0][j]==0 for j in range(N))
    G0=Matrix(K['short_basis_G0']);G2=Matrix(K['long_basis_G2']);det=(G0.det(),G2.det());assert all(v for v in det) and tuple(map(str,det))==tuple(K['basis_det']);assert all(G2[X,i]==0 for i in range(Q[1])if i!=X) and G2[X,X]
    proof=[]
    for dic,G,hole in zip(raw,(G2,G0),(K['B_holes'],K['C_holes']),strict=True):
        q=G.rows;R=G.inv().T;M={i%q for i in hole};assert all(i//q==X for i in hole);left=[i for i in range(q)if i not in M];drop=[]
        for v,I in dic.items():
            w=Matrix([v])*R
            if all(w[j]==0 for j in left):drop.extend(I)
        proof.append(set(drop))
    assert proof[0]==set(K['B_cohort']) and proof[1]==set(K['C_cohort']);assert not (proof[0]&proof[1]);assert proof[0]|proof[1]==set(K['dropped'])
    assert len(T)-sum(map(len,proof))==K['rank']
    RR=dict(shape=Q,d=r,k=k,target_h=h,rank=K['rank'],original=K['source_rank'],native_source_sha256=hs,B_rays=len(raw[0]),C_rays=len(raw[1]),raw_B_multiplicity=dict(Counter(map(len,raw[0].values()))),raw_C_multiplicity=dict(Counter(map(len,raw[1].values()))),deleted_B=len(proof[0]),deleted_C=len(proof[1]),disjoint=True,weighted_circuit_dimension=1)
    (D/'audit_B_E51_double_cohort_exact_support_result.json').write_text(json.dumps(RR,indent=2)+'\n');print(RR,flush=True)
if __name__=='__main__':check(B/'29x33x33_m14680_Q_B-E51-dual-cohort-B8-C8-certificate.json')
