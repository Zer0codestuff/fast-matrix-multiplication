"""Exact rank after trying compatible zero and projective-equality constraints.

The unperturbed comparator receives the identical full common-leg compression.
The projective ratio trial palette is finite; this is not an optimum proof.
"""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict, Counter
from fractions import Fraction as F
from random import Random
import gzip,sys,json,time,subprocess,hashlib
from sympy import Matrix,eye
from complete_fmm_crop import rows
from compile_E35_punctured_band_cost import substitute
from install_E51_column_aggregate import normalize,norm,write
from E35_logical_potential_exact import directions
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace
from apply_E35_logical_potential_cover import Eq,add
from compress_projected_common_leg import one


def chart(J,mode):
 S=tuple(J['shape']);masks=[frozenset(J.get(k+'_holes',[]))for k in 'ABC'];a,b,c=S;d=a//2;N=2*d+1;k0=sum(n==2*d for n in S);assert mode==2 or k0>=2;assert mode!=1 or k0==3
 P,Q=rebase(N);Fill,S0=explicit_completion(N,tuple(range(k0)));assert S==tuple(S0);K=raw_module(N,False);tag=tuple(t for _,A in trace(K,d)for t in A);g=directions(d);m=2*d+1
 G=[Matrix(J[x])if x in J else eye(S[k])for k,x in enumerate(('short_basis_G0','inner_basis_G1','long_basis_G2'))];H=[T.inv().T for T in G]
 def sparse(X):return [tuple((i,F(v))for i,v in enumerate(R)if v)for R in X.tolist()]
 G,H=list(map(sparse,G)),list(map(sparse,H));data=[]
 for k in range(3):
    z=(k+1)%3;n=S[k]*S[z];Y=[]
    for i,j in product(range(S[k]),range(S[z])):
        Y.append(tuple((a*S[z]+b,s*t)for a,s in G[k][i]for b,t in H[z][j]if a*S[z]+b not in masks[k]))
    ghost=(m-1,g,'coherent')if k==mode else None
    if ghost:Y.extend(((n+i,F(1)),)for i in range(m))
    U,O=build_map(N,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,ghost=ghost,free_gamma=ghost is not None);C,OO=substitute(U,O,n+(m if ghost else 0),Y);F0=rows(C)
    TK=[]
    for u in OO:
        z=F0(u);TK.append(({i:v for i,v in z.items()if i<n},{i-n:v for i,v in z.items()if i>=n})if ghost else (lambda r:(r[0],tuple(r[1])))(normalize(z)))
    data.append(TK)
 return S,tag,data,masks,m


def compressed(U,maxpasses=5):
 stats=[]
 for step in range(maxpasses):
    before=len(U)
    for k in range(3):
        H=defaultdict(list)
        for w,V in U:
            h,t=norm(V[k]);z=list(V);z[k]=h;H[h].append((w*t,tuple(z)))
        UU=[]
        for R in H.values():
            T=one(R,k)if len(R)>1 else None
            UU.extend(R if T is None else T)
        stats.append(len(U)-len(UU));U=UU
    if len(U)==before:break
 return U,stats


def key(A,B):
 if not A:return None
 h=A[min(A)];return tuple((i,v/h)for i,v in sorted(A.items())),tuple((i,v/h)for i,v in sorted(B.items()))

def run(cert,mode,steps):
 t0=time.monotonic();p=Path(cert);J=json.loads(p.read_text());S,tag,data,masks,m=chart(J,mode);others=[k for k in range(3)if k!=mode]
 D=[];groups=[defaultdict(list)for k in others];eligible=[];known=Eq();raw0=0
 for i,T in enumerate(zip(*data,strict=True)):
    if not all(T[k][0]for k in others):continue
    V,A=T[mode];raw0+=bool(V);eligible.append(i);D.append((i,V,A));D0=[]
    for k,G in zip(others,groups,strict=True):G[T[k][1]].append(i)
    if not V:assert known.add(A,{})>=0
 assert raw0==J.get('rank',raw0),(raw0,J.get('rank'))
 print('chart ready',len(D),raw0,len(known.R),time.monotonic()-t0,flush=True)
 def build(X):
    U=[];act=[]
    for i,V,A in D:
        W=V.copy()
        for j,c in A.items():add(W,X[j],c)
        q,Y=normalize(W)
        if not q:continue
        T=[data[k][i]if k!=mode else(q,tuple(Y))for k in range(3)];wt=T[0][0]*T[1][0]*T[2][0];assert wt;U.append((wt,tuple(t[1]for t in T)));act.append(i)
    VV,stat=compressed(U);return (len(VV),len(U)),VV,stat
 X=[{}for _ in range(m)];best,U,stat=build(X);initial,initU=best,U
 print('matched baseline',best,stat,'seconds',time.monotonic()-t0,flush=True)
 winner=X;log=[];R=defaultdict(Counter)
 for i,V,A in D:
    z=key(A,{i:-v for i,v in V.items()})
    if z:R[z]['oldzero' if not V else 'zero']+=1
 found=0
 for k,G in zip(others,groups,strict=True):
    q=next(c for c in others if c!=k)
    for L in G.values():
        for i,j in combinations(L,2):
            X,A=data[mode][i];Y,B=data[mode][j];
            if not(A or B):continue
            if not(X and Y):continue
            # Equal fixed second legs already combine at every potential.
            if data[q][i][1]==data[q][j][1]:continue
            palette={F(1),F(-1),F(2),F(-2),F(1,2),F(-1,2)}
            count=Counter(X[z]/Y[z]for z in X.keys()&Y.keys());palette.update(v for v,n in count.most_common(2))
            for v in palette:
                C=A.copy();add(C,B,-v);W={i:-w for i,w in X.items()};add(W,Y,v);z=key(C,W)
                if z:R[z]['oldpair' if not W else 'pair']+=1;found+=1
 print('pairs candidate',found,'distinct conditions',len(R),'seconds',time.monotonic()-t0,flush=True)
 rng=Random(549463);visited=set();choices=[]
 for s in range(steps):
    preserve=s%4<2;K=known.copy()if preserve else Eq();order=[]
    for (a,b),c in R.items():
        # Most trials preserve every prior zero; others permit trade-offs.
        w=c['oldzero']*(2,3,1,1.3)[s%4]+c['zero']*(1.2 if s%3==0 else .7)+c['oldpair']*(1 if s%3!=1 else .45)+c['pair']
        if w:order.append((w*(.78+.44*rng.random()if s>1 else 1),a,b))
    order.sort(key=lambda z:(-z[0],len(z[1]),len(z[2]),z[1],z[2]));force=0 if s<4 else 1+(s-4)//4
    if force:
        weird=[(a,b)for _,a,b in order if b];j=(force-1)%len(weird);a,b=weird[j];K.add(a,b)
    for w,a,b in order:
        K.add(a,b)
        if len(K.R)==m:break
    X=K.solution(m);Q=tuple(tuple(sorted(x.items()))for x in X)
    if Q in visited:continue
    visited.add(Q);score,U,stat=build(X)
    log.append(dict(trial=s,score=score,rounds=stat,preserved_old_zeros=preserve));print(log[-1],'seconds',time.monotonic()-t0,flush=True)
    if score<best:best,bestU,winner=score,U,X
 def emit(U,stem):
    name=stem+'.txt.gz';h=hashlib.sha256();r=len(U)
    with gzip.GzipFile(filename=name,mode='wb',mtime=0,compresslevel=3)as z:
        class Sink:
            def write(self,q):h.update(q);z.write(q)
        f=Sink();f.write((' '.join(map(str,('FMMQ1',*S,r)))+'\n').encode());
        for w,V in U:write(f,w,V)
    raw=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',name,*[f'{k}:{i}'for k,M in enumerate(masks)for i in sorted(M)]],text=True);V=json.loads(raw);assert V['violations']==0
    Path(stem+'.verify.log').write_text(raw);return dict(archive=name,verification=V,sha256_uncompressed=h.hexdigest())
 lab=hashlib.sha256(p.read_bytes()).hexdigest()[:10];report=dict(shape=S,prior=initial,mode=mode,score=best,scope='matched full common-factor cohort compression with same max passes; bounded rational potential constraints, not rank optimum',condition_types=dict(sum((c for c in R.values()),Counter())),tested_distinct=len(visited),log=log,seconds=time.monotonic()-t0)
 if best[0]<initial[0]:
    stem='x'.join(map(str,S))+f'_m{best[0]}_Q_B-E35-LOGICAL-POTENTIAL-MERGE-MODE{mode}-{lab}';report['candidate']=emit(bestU,stem);report['control']=emit(initU,stem+'-no-potential-control');report['witness']=[[(i,str(v))for i,v in sorted(A.items())]for A in winner]
 Path(p.name.removesuffix('-certificate.json')+f'-logical-potential-merge-leg{mode}.json').write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items()if k not in ('log','witness')},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
