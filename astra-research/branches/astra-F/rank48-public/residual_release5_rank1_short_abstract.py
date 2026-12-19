#!/usr/bin/env python3
"""Certify rank-one short support via abstract factor spans, exterior maps and projected merges."""
from collections import Counter
from functools import lru_cache
from itertools import product,permutations,combinations
from pathlib import Path
import argparse,json,time
from residual_release5_rank1_multi_conditional import bdim,maps,admits,S
from residual_release5_rank1_contraction_support import rank_cut
from residual_structure import rank,xor_words
from residual_release4_outer_matroid_deficiency import spaces
from residual_sat import system,solve
D=Path(__file__).resolve().parent
N='4x4x4_48_201'
def basis(U):return tuple(x for x,j in system(U).values())
def word(X,w):return tuple(sum((u>>j&1)<<i for i,u in enumerate(X)) for j in range(w))
def tr(x,p):return sum((x>>j&1)<<i for i,j in enumerate(p))
def dualpart(U,V):
    R=tuple(sum(((u&v).bit_count()%2)<<j for j,v in enumerate(V)) for u in U)
    if rank(R)!=1:return None
    b=next(r for r in R if r)
    return sum(bool(r)<<i for i,r in enumerate(R)),b

def abstract(w):
    # row spaces Up/Vp determine coefficient arrays up to change of factor-span coordinates.
    T=sorted(set(spaces(w))-{(0,)})
    L=[(u,basis(u)) for u in T];O=[];Z={}
    P=list(permutations(range(w)))
    for U,u in L:
        for V,v in L:
            if len(u)+len(v)>w+1:continue
            gh=dualpart(u,v)
            if gh is None:continue
            a,b=word(u,w),word(v,w)
            if not all(a) or not all(b) or len(set(zip(a,b)))!=w:continue
            key=(U,V)
            if key in Z:continue
            for p in P:
                Z[(tuple(sorted(tr(x,p) for x in U)),tuple(sorted(tr(x,p) for x in V)))]=key
            autos=[p for p in P if (tuple(sorted(tr(x,p) for x in U)),tuple(sorted(tr(x,p) for x in V)))==key]
            O.append((a,b,*gh,autos))
    return O
def abstract22(w):
    # Every GL2(F2) action permutes the three nonzero words.
    P=list(permutations((1,2,3)));R=[]
    if not 1<=w<=9:return R
    for A in combinations(tuple(product((1,2,3),repeat=2)),w):
        x,y=map(tuple,zip(*A))
        if rank(x)!=2 or rank(y)!=2:continue
        L=tuple(sum(((u>>i)&(v>>j)&1) for u,v in A)%2 for i,j in product(range(2),repeat=2))
        Q=tuple(L[i*2]+(L[i*2+1]<<1) for i in range(2))
        if rank(Q)!=1:continue
        a0=sum(bool(a)<<j for j,a in enumerate(Q));b0=next(a for a in Q if a)
        O=[tuple((p[u-1],q[v-1]) for u,v in A) for p,q in product(P,repeat=2)]
        if min(tuple(sorted(t)) for t in O)!=A:continue
        autos=sorted(set(tuple(A.index(z) for z in t) for t in O if tuple(sorted(t))==A))
        R.append((x,y,a0,b0,autos))
    return R
def abstract32(w):
    # All GL3×GL2 equivalences of sets of distinct profiles on 7×3 points.
    A=list(product(range(1,8),range(1,4)));I={q:i for i,q in enumerate(A)}
    G=[]
    for p in permutations(range(1,8),3):
        if rank(p)!=3:continue
        for q in permutations(range(1,4),2):
            G.append(tuple(I[lin(p,a),lin(q,b)] for a,b in A))
    D={};out=[]
    for R in combinations(range(21),w):
        rr=tuple(A[i] for i in R);x,y=map(tuple,zip(*rr))
        if rank(x)!=3 or rank(y)!=2:continue
        K=sum(1<<j for j in R)
        if K in D:continue
        M=[xor_words(b for a,b in rr if a>>i&1) for i in range(3)]
        if rank(M)!=1:continue
        a0=sum(bool(a)<<j for j,a in enumerate(M));b0=next(a for a in M if a)
        for g in G:D[sum(1<<g[j] for j in R)]=True
        G0=sorted(set(tuple(R.index(g[j]) for j in R) for g in G if all(g[j] in R for j in R)))
        out.append((x,y,a0,b0,G0))
    return out
def lin(C,a):return xor_words(x for j,x in enumerate(C) if a>>j&1)
def morph(d,q,z):
    i=q.bit_length()-1
    for A in product(range(8),repeat=d-1):
        p=list(A[:i])+[0]+list(A[i:])
        p[i]=z^lin(p,q);yield tuple(p)

def packed(T):
    a,b,c=T
    return sum(((a>>i)&(b>>j)&(c>>k)&1)<<(9*i+3*j+k) for i,j,k in product(range(3),repeat=3))
PT={T:packed(T) for T in product(range(8),repeat=3)}
BV={(u,v):tuple(q for q in range(8) if q in u and not any((q&r).bit_count()%2 for r in v)) for u,v in product(S,repeat=2)}
CHA=[tuple(tuple(tuple(9*x[0]+3*x[1]+x[2] for h in range(3) for x in [tuple(dict(((m,h),((m+1)%3,i),((m+2)%3,j)))[k] for k in range(3))]) for j in range(3)) for i in range(3)) for m in range(3)]
@lru_cache(maxsize=16384)
def cube_bounds(K):
    out=[]
    for m in range(3):
        F=[[sum((K>>z&1)<<h for h,z in enumerate(CHA[m][i][j])) for j in range(3)] for i in range(3)]
        R=[rank([sum(((x&q).bit_count()%2)<<j for j,x in enumerate(l)) for l in F]) for q in range(8)]
        L={U:(sum(R[q] for q in U)+len(U)//2-1)//(len(U)//2) for U in S if len(U)>1}
        out.append({V:max([0]+[L[U] for U in L if len(BV[U,V])==len(U)]) for V in S})
    return out
@lru_cache(maxsize=None)
def maps2(U):
    V,L=maps(U)
    return tuple(V[1<<i,1<<j,1<<k] for i,j,k in product(range(3),repeat=3)),L
def im(V,K):
    x=0
    while K:
        q=K&-K;x^=V[q.bit_length()-1];K^=q
    return x
def main(args):
    F=json.loads((D/(N+'_release5_hard_embedding.json')).read_text())
    A=tuple(tuple(v>>8 for v in x) for x in F['outer_factors'])
    assert [i for i,t in enumerate(A) if t[2]&4]==[2]
    base=A[2];w=args.w
    O=abstract22(w) if args.rank22 else abstract32(w) if args.rank32 else abstract(w)
    print('abstract',w,len(O),[(max(a).bit_length(),max(b).bit_length(),sum(len(set(a))==1 for _ in range(1)),len(S0)) for a,b,a0,b0,S0 in O],flush=True)
    if args.scan:return
    @lru_cache(maxsize=None)
    def deficiency(P,drop,s):
        old=[x for j,x in enumerate(A) if j not in drop]
        if not any(all(rank(list(P[m])+[a[m] for j,a in zip(T,old) if j==m])==len(P[m])+T.count(m) for m in range(3)) for T in product(range(3),repeat=len(old))):return None
        out=[]
        for U in product(S,repeat=3):
            if any(any(x not in U[m] for x in P[m]) for m in range(3)):continue
            lim=9-s-len(drop)+sum(map(len,P))-sum(map(bdim,U))-sum(any(a[m] not in U[m] for m in range(3)) for a in old)
            if lim>=0:out.append((U,lim))
        return out
    @lru_cache(maxsize=380000)
    def cert(P,drop,s,K):
        U1=deficiency(P,drop,s)
        if U1 is None:return False
        for U,lim in U1:
            if max(cube_bounds(K)[m][U[m]] for m in range(3))>lim:continue
            V,L=maps2(U);y=im(V,K)
            if admits(y,L,lim):return False
        return True
    @lru_cache(maxsize=None)
    def options(d,A1):
        W=[]
        for U in spaces(d):
            E0=tuple(sorted(lin(A1,a) for a in U))
            if len(set(E0))!=len(U):continue
            quotient=[min(x^a for a in U) for x in range(1<<d)]
            W.append((basis(E0),quotient))
        return W
    allq=list(product(range(4,8),repeat=w));result=[]
    tag=('_rank22' if args.rank22 else '_rank32' if args.rank32 else '')+('_'+str(args.index) if args.index is not None else '')+('_dims'+args.dims if args.dims else '')
    path0=D/(N+f'_hard5_rank1_short_abstract_{w}'+tag+'.json')
    if args.follow:
        H=json.loads(path0.read_text())
        for J in H:
            i=J['shape'];a,b,a0,b0,autos=O[i]
            dA,dB=max(a).bit_length(),max(b).bit_length()
            SA,SB=system(a),system(b)
            fail=[];tic=time.monotonic()
            for X,Q in J['not_excluded']:
                E1=tuple(xor_words(t[0] for j,t in enumerate(X) if solve(SA,1<<z)>>j&1) for z in range(dA))
                E2=tuple(xor_words(t[1] for j,t in enumerate(X) if solve(SB,1<<z)>>j&1) for z in range(dB))
                assert list(map(list,zip((lin(E1,u) for u in a),(lin(E2,v) for v in b))))==X
                K=xor_words(PT[t] for t in A)^xor_words(PT[u,v,c] for (u,v),c in zip(X,Q))
                C=set()
                for A0,B0 in product(options(dA,E1),options(dB,E2)):
                    P1,Q1=A0;P2,Q2=B0
                    GG={}
                    for u,v,c in zip(a+(a0,),b+(b0,),tuple(Q)+(base[2],)):
                        uv=(Q1[u],Q2[v])
                        if all(uv):GG[uv]=GG.get(uv,0)^c
                    labels=[t for t in GG.values() if t]
                    for e in range(1,1+min(len(labels),3)):
                        for P3 in combinations(labels,e):
                            if rank(P3)<e:continue
                            gain=w-len(GG)+e
                            if gain>0:C.add(((P1,P2,tuple(sorted(P3))),(2,),gain))
                C=sorted(C,key=lambda y:(sum(map(len,y[0]))-y[2],-y[2],y[0]))
                if not any(cert(P,drop,s,K) for P,drop,s in C):fail.append([X,Q])
            print('follow shape',i,'closed',len(J['not_excluded'])-len(fail),'/',len(J['not_excluded']),'seconds',round(time.monotonic()-tic,1),flush=True)
            result.append(dict(J,not_excluded=fail,follow_excluded=len(J['not_excluded'])-len(fail)))
        path0.with_name(path0.stem+'_follow.json').write_text(json.dumps(result,separators=(',',':'))+'\n');return
    for i,(a,b,a0,b0,autos) in enumerate(O):
        if args.index is not None and i!=args.index:continue
        dA,dB=max(a).bit_length(),max(b).bit_length()
        if args.dims and str(dA)+str(dB)!=args.dims:continue
        start=time.monotonic();ct=Counter();fail=[];origin=xor_words(PT[t] for t in A)
        for E1,E2 in product(morph(dA,a0,base[0]),morph(dB,b0,base[1])):
            if args.rank32 and (rank(E1)!=1 or rank(E2)!=1):continue
            X=tuple(zip((lin(E1,x) for x in a),(lin(E2,x) for x in b)))
            mx=min(tuple(X[j] for j in p) for p in autos)
            if X!=mx:continue
            AUT=[p for p in autos if tuple(X[j] for j in p)==X]
            C=set()
            for A0,B0 in product(options(dA,E1),options(dB,E2)):
                P1,Q1=A0;P2,Q2=B0
                GG={(Q1[u],Q2[v]) for u,v in zip(a+(a0,),b+(b0,)) if Q1[u] and Q2[v]}
                s=w-len(GG)
                if s<=0:continue
                P=(P1,P2,())
                # Dropped old #2 is paid for in GG even when not killed.
                C.add((P,(2,),s))
            C=sorted(C,key=lambda y:(sum(map(len,y[0]))-y[2],-y[2],y[0]))
            for Q in allq:
                XX=tuple(zip(tuple(x for x,y in X),tuple(y for x,y in X),Q))
                if any(Q>tuple(Q[j] for j in p) for p in AUT):continue
                K=origin^xor_words(PT[t] for t in XX)
                ok=any(cert(P,drop,s,K) for P,drop,s in C)
                ct['total']+=1;ct['closed']+=ok
                if not ok:fail.append([list(X),Q])
        print('shape',i,a,b,'old',a0,b0,'counts',dict(ct),'sec',round(time.monotonic()-start,1),'cache',cert.cache_info(),flush=True)
        result.append({'shape':i,'a':a,'b':b,'a0':a0,'b0':b0,'counts':ct,'not_excluded':fail})
        path0.write_text(json.dumps(result,separators=(',',':'))+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('w',type=int);p.add_argument('--index',type=int);p.add_argument('--dims');p.add_argument('--rank22',action='store_true');p.add_argument('--rank32',action='store_true');p.add_argument('--scan',action='store_true');p.add_argument('--follow',action='store_true');main(p.parse_args())
