"""Simultaneous six-coordinate restriction, optimizing both free triangular gauges.
Rows A and columns C share one contraction. On eliminated coordinates R choose
C_R=0 and freely complete A_R; on L choose A_L=0 and freely complete C_L.
The two gauges can then be chosen independently, and survival is their intersection.
"""
from collections import defaultdict,Counter
from fractions import Fraction as F
import gzip,json,sys,gc,math
import numpy as np
from C22_six_cut_parametric import gauge_pivots,labels
from lita_multi_cut import square,ref
from lita_exact_block_rank import BASE,OLD,normalize,dense,write
from C22_pencil_fallback import run_pencil
from lita_triangle_bridge import tensor
from construct import scaled_inverse,magnitude,I64_MAX

def init(n):
    z=json.load(gzip.open(OLD/'recipes.json.gz','rt'));v=next(x for k,x in z.items() if k.startswith(f'{n-4}x{n}x{n}_'));d=n//2
    S=square(ref,n);F0,G=gauge_pivots(d);A=labels(d);G[2]=A['T',0,2,d,9];F0[3]=A['T',0,1,3,4];
    steps=[*v['steps'][:4],dict(cut=(0,0,'col'),square_ids=True,pivots=F0),dict(cut=(0,d-3,'row'),square_ids=True,pivots=G)]
    live=list(range(n));rows=[];cols=[];pivR=[];pivL=[]
    for t in steps:
        _,q,s=t['cut'];r=live.pop(q);assert t['square_ids'];W=t['pivots']
        if s=='row':rows.append(r);pivR.extend(W)
        else:cols.append(r);pivL.extend(W)
    assert len(set(pivR))==len(pivR)==3*n and len(set(pivL))==len(pivL)==3*n
    assert list(map(int,S.ids))==list(range(S.rank)) and n==S.shape[0];
    X=S.factors[0];Z=S.factors[2].transpose(0,2,1);pairs=[]
    for Y,f,p in [(X,rows,pivR),(Z,cols,pivL)]:
        pairs.append((Y[:,f,:].reshape(S.rank,-1),Y[:,live,:].reshape(S.rank,-1),p))
    return S,pairs,live,rows,cols

def eliminate(B,D,P):
    den,inv=scaled_inverse(B[P]);assert len(P)*magnitude(B)*magnitude(inv)<=I64_MAX;A=B@inv
    assert len(P)*magnitude(A)*magnitude(D)+den*magnitude(D)<=I64_MAX
    return den*D-A@D[P],A,den

def options(R,M,alive,cap=10):
    N=R.shape[0];Y=R.any(axis=1);base=int((Y&alive).sum());prs=(65521,65519);J=[];rng=np.random.default_rng(81499)
    for p in prs:
        H=rng.integers(0,p,size=(R.shape[1],3),dtype=np.int64);J.append((R%p)@H%p)
    all0=[];ct=Counter()
    for i,c in enumerate(M.T):
        Z=~Y&alive&(c!=0);need=int(Z.sum());I=np.flatnonzero(Y&alive&(c!=0));
        # A pivot may be from an invisible opposite factor. It cannot improve
        # over a visible representative of its gauge effect.
        K=I[(c[I]%prs[0]!=0)&(c[I]%prs[1]!=0)]
        if len(K)==0:continue
        proj=[]
        for p,X in zip(prs,J):
            v=c[K]%p;u=np.array([pow(int(x),-1,p) for x in v],dtype=np.int64);proj.append(X[K]*u[:,None]%p)
        G=defaultdict(list)
        for j,k in enumerate(K):G[tuple(proj[0][j])+tuple(proj[1][j])].append(int(k))
        for g in G.values():
            n0=len(g)-need
            if n0>=-1:ct[n0]+=1
            if n0>0:all0.append((n0,i,g[0],g,need))
    return base,ct,sorted(all0,key=lambda q:(-q[0],q[1],q[2]))[:cap]

def materialize(n,S,live,E,P,tag,do_write=True):
    U,_,denA=E[0];V,_,denC=E[1];N=S.rank;A=labels(n//2);m=len(live);mask=U.any(axis=1)&V.any(axis=1);D=[];idx=[]
    for i in np.flatnonzero(mask):
        R=[];w=S.weights[i]/(denA*denC);C=V[i].reshape(m,n).T.ravel()
        for mat in (U[i],S.factors[1][i].ravel(),C):
            j=np.flatnonzero(mat);b,r=normalize({int(k):int(mat[k]) for k in j});w*=r;R.append(b)
        idx.append(int(i));D.append((w,*R))
    gid={k:i for i,k in enumerate(idx)};gone=set();new=[];log=[]
    for r in range(n//2):
        I=[A['B',r,j] for j in [14,16,15,23,0]]
        if not set(I).issubset(gid):continue
        I=[gid[k] for k in I];T=[(D[i][0],D[i][3],D[i][1],D[i][2]) for i in I];Y,l,st=run_pencil(T);log.append((r,l,st));
        if not Y:continue
        assert tensor(T)==tensor(Y);gone.update(I);new.extend((w,aa,bb,cc) for w,cc,aa,bb in Y)
    Q=[v for i,v in enumerate(D) if i not in gone]+new;out=BASE/f'{m}x{n}x{n}_m{len(Q)}_C22_jointcut_{tag}_Q.txt.gz';
    if do_write and not out.exists():write(out,(m,n,n),Q)
    return dict(raw=len(D),rank=len(Q),file=out.name,borders=log,pivots=P)

def run(n,maxtr=4):
    S,Z,live,rows,cols=init(n);P=[list(x[2]) for x in Z];E=[eliminate(B,D,p) for B,D,p in Z];print('raw baseline',n,rows,cols,int((E[0][0].any(axis=1)&E[1][0].any(axis=1)).sum()),flush=True);B0=materialize(n,S,live,E,P,'baseline');records=[B0];print('baseline',B0['raw'],B0['rank'],flush=True)
    assert n!=28 or B0['raw']==9127 and B0['rank']==9124,B0
    for k in range(maxtr):
        ret=[]
        for ax in (0,1):
            U,A,d0=E[ax];B,D,_=Z[ax];alive=E[1-ax][0].any(axis=1);base,ct,opts=options(U,A,alive);print('prospect',k,ax,base,dict(ct),[(g,p,j) for g,p,j,*_ in opts],flush=True)
            for g,p,j,dead,need in opts[:5]:
                W=P[ax].copy();W[p]=j;EE=list(E);EE[ax]=eliminate(B,D,W);PP=list(P);PP[ax]=W
                raw=int((EE[0][0].any(axis=1)&EE[1][0].any(axis=1)).sum());assert raw<=base;rec=materialize(n,S,live,EE,PP,f'step{k}-axis{ax}-{p}-{j}');
                rec.update(axis=ax,slot=p,replacement=j,old=P[ax][p],immediate_gain=base-raw,groups=dead,old_zeros_alive=need);records.append(rec);ret.append((rec['rank'],raw,EE,PP,rec));print('candidate',k,ax,rec['raw'],rec['rank'],rec['file'],flush=True)
        if not ret:break
        w=min(ret,key=lambda q:(q[0],q[1]));_,_,E,P,r=w;print('best',k,r['raw'],r['rank'],r['file'],flush=True)
    (BASE/f'C-FMM-26-simultaneous-six-cut-n{n}-k{maxtr}.json').write_text(json.dumps(records,indent=2)+'\n')

if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
