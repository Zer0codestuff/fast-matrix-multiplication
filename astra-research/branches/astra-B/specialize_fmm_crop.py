"""Restrict a compiled E12/E20 witness in its physical matrix coordinates."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import argparse, gc, json, random, gzip, hashlib, math
from functools import lru_cache

from e12_circuit import circuit,Tape,N,weighted_adjoint
from e20_lane_adjoint import synth
from fast_exact_trace_merge import zero, mod, merge,P

def projection(T,O,keep,fix=None):
    n=sum(keep);U=Tape(n);v=[U.zero];j=0;assert len(keep)==T.n
    for use in keep:
        v.append(U.atom(j) if use else U.zero);j+=bool(use)
    assert j==n
    if fix:
        slots=list(v)
        for i,(base,c) in fix.items():assert slots[base+1].x;v[i+1]=slots[base+1]*c
    def V(i):return v[i] if i>=0 else -v[-i]
    for k,i,j in T.code[1+T.n:]:v.append(V(i)+V(j) if k=='A' else V(i)*j)
    return U,[V(i).x for i in O],[abs(x.x) for x in v]

def sparse_zeros(T,O):
    rnd=random.Random(63178);v=[0]+[rnd.randrange(1,P) for _ in range(T.n)]
    def val(i):return v[i] if i>=0 else -v[-i]
    for op,a,b in T.code[1+T.n:]:
        v.append((val(a)+(val(b) if op=='A' else 0))%P if op=='A' else val(a)*mod(b)%P)
    candidates=sorted(set(abs(i) for i in O if i and not val(i)))
    Z={i for i in candidates if zero(T,[(i,F(1))])}
    return frozenset(Z),len(candidates)

def grouped_modes(Y,V,W,ids=None):
    """Exact distributivity: replace groups with two identical projective factors."""
    V=[list(o) for o in V]
    z=[];track=None if ids is None else [(t,) for t in ids]
    for again in range(3):
        did=0
        for mode in range(3):
            p,q=(mode+1)%3,(mode+2)%3;by=defaultdict(list)
            for i,(a,b) in enumerate(zip(V[p],V[q],strict=True)):
                by[abs(a),abs(b)].append(i)
            sizes=Counter(len(g) for g in by.values() if len(g)>=2)
            if not sizes:continue
            R=[[],[],[]];U=[];C=Y[mode];by0=0;T1=[];exact_cases=[]
            for key,ids in by.items():
                if len(ids)==1:
                    i=ids[0]
                    for t in range(3):R[t].append(V[t][i])
                    U.append(W[i])
                    if track is not None:T1.append(track[i])
                    continue
                wi=[W[i]*(1 if V[p][i]*V[q][i]>0 else -1) for i in ids]
                common=abs(min(wi,key=lambda a:(a.denominator+abs(a.numerator),-sum(abs(b)==abs(a) for b in wi))))
                x=sum((w/common)*N(C,V[mode][i]) for w,i in zip(wi,ids))
                if track is not None:
                    stamp=[j for i in ids for j in track[i]]
                    exact_cases.append((stamp,not x.x))
                    if x.x:T1.append(tuple(stamp))
                if not x.x:by0+=1;continue
                R[mode].append(x.x);R[p].append(key[0]);R[q].append(key[1]);U.append(common)
            saves=len(W)-len(U);assert saves
            z.append(dict(leg=mode,groups=dict(sizes),zero_groups=by0,removed=saves))
            if track is not None:z[-1]['source_indices']=exact_cases;track=T1
            V=R;W=U;did+=saves
        if not did:break
    return V,W,z

def write_factors(path,n,Y,V,W):
    def row_loader(T):
        @lru_cache(maxsize=16384)
        def row(j):
            if not j:return {}
            if j<0:return {i:-v for i,v in row(-j).items()}
            if j<=T.n:return {j-1:F(1)}
            k,a,b=T.code[j]
            if k=='S':return {i:v*b for i,v in row(a).items()}
            A=dict(row(a))
            for i,v in row(b).items():
                x=A.get(i,F(0))+v
                if x:A[i]=x
                elif i in A:del A[i]
            return A
        @lru_cache(maxsize=8192)
        def clear(j):
            f=row(j);assert f
            L=math.lcm(*(x.denominator for x in f.values()))
            V=sorted((i,int(L*x)) for i,x in f.items())
            g=math.gcd(*(a for i,a in V))*(1 if V[0][1]>0 else -1)
            q=' '.join(map(str,[len(V),*(u for i,a in V for u in (i,a//g))]))
            return q,F(g,L)
        return clear
    h=hashlib.sha256();R=[row_loader(t) for t in Y]
    with gzip.GzipFile(filename=str(path),mode='wb',mtime=0) as out:
        def emit(s):z=(s+'\n').encode();h.update(z);out.write(z)
        emit('FMMQ1 '+' '.join(map(str,(*n,len(W)))))
        for i,w in enumerate(W):
            Q=[]
            for p in range(3):
                q,b=R[p](V[p][i]);Q.append(q);w*=b
            emit(f'{w.numerator} {w.denominator} '+' '.join(Q))
    return dict(archive=str(path),sha256_uncompressed=h.hexdigest())

def cropped(raw,d,drop,style,tries=1,group=False,shear=None,catalog=None,structure=False,reusable=False):
    ss,T,O,W,synthetic,front=raw
    n=[s-len(x) for s,x in zip(ss,drop)]
    masks=[[a not in drop[i] and b not in drop[(i+1)%3]
            for a,b in product(range(ss[i]),range(ss[(i+1)%3]))] for i in range(3)]
    fix=[None]*3
    if shear:
        i,j,u,v=shear;assert drop==[{i},set(),set()] and i!=j
        a,b,c=ss
        fix[0]={i*b+x:(j*b+x,u) for x in range(b)}
        fix[2]={e*a+i:(e*a+j,v) for e in range(c)}
        fix[2].update({e*a+j:(e*a+j,1-u*v) for e in range(c)})
    Y,Q,M=zip(*(projection(t,o,k,f) for t,o,k,f in zip(T,O,masks,fix)))
    if style=='basic':z=[frozenset() for _ in Y];zcounts=[0]*3
    else:z,zcounts=zip(*(sparse_zeros(t,o) for t,o in zip(Y,Q)))
    assert all(t.n==n[i]*n[(i+1)%3] for i,t in enumerate(Y))
    vanish=Counter();J=[];ZZ=0
    for j,w in enumerate(W):
        dead=tuple(i for i,o in enumerate(Q) if not o[j] or abs(o[j]) in z[i])
        if not w:ZZ+=1
        elif not dead:J.append(j)
        else:vanish[','.join(map(str,dead))]+=1
    V=[[o[j] for j in J] for o in Q];X=[W[j] for j in J]
    f={M[2][i] for i in front if M[2][i]}
    A,B,_=weighted_adjoint(Y[2],V[2],X,[synthetic[i] for i in J],f,F(d-2))
    L=[sum(t.live(o)[1].values()) for t,o in zip(Y[:2],V)]
    stats=dict(tape=style,deleted=len(W)-len(X),vanish_by_leg=dict(vanish),zero_candidates=zcounts,exact_zero_distinct=list(map(len,z)))
    if structure:stats['vanished_source_indices']=[(i,tuple(j for j in range(3) if not Q[j][i] or abs(Q[j][i]) in z[j])) for i in range(len(W)) if W[i] and i not in setJ] if (setJ:=set(J)) else []
    audits=[(A,B,L+ [sum(A.live(B)[1].values())],'front',Y,V,len(X),X)]
    if style=='merge':
        M=[merge(t,o,False) for t,o in zip(Y,V)]
        Ya,Va,ratios,me=zip(*M)
        newW=[w*a*b*c for w,a,b,c in zip(X,*ratios)]
        group_log=[]
        if group:Va,newW,group_log=grouped_modes(Ya,Va,newW,J if structure else None)
        E,ee=synth(Ya[2],Va[2],newW,'one')
        L0=[sum(t.live(o)[1].values()) for t,o in zip(Ya[:2],Va)]
        audits.append((E,ee,L0+[sum(E.live(ee)[1].values())],'proportion',Ya,Va,len(newW),newW))
        stats['merge']=me;stats['groups']=group_log
    A,B,counts,mode,YY,VV,rank,weight=min(audits,key=lambda c:sum(c[2])+c[6]);a,b,c=n
    rng=random.Random(183910)
    for it in range(tries):
        v=[[F(rng.randrange(-7,8),rng.randrange(1,8)) for _ in range(t.n)] for t in YY[:2]]
        L,R=[t.evaluate(y,o) for t,y,o in zip(YY,v,VV)];Y0=A.evaluate([l*r for l,r in zip(L,R,strict=True)],B)
        assert Y0==[sum(v[0][i*b+j]*v[1][j*c+k] for j in range(b)) for k in range(c) for i in range(a)]
    J=write_factors(catalog,n,YY,VV,weight) if catalog else {}
    result=dict(**J,shape=n,products=rank,linear=sum(counts),phase=counts,mode=mode,stats=stats,
                dense_output_checks=tries*a*c,drop=tuple(sorted(q) for q in drop),
                shear=None if not shear else list(map(str,shear)))
    if reusable:return result,(n,YY,VV,weight,[False]*rank,set())
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser(__doc__);p.add_argument('d',type=int);p.add_argument('--variant',default='e20')
    p.add_argument('--style',choices=('basic','exact','merge'),default='exact');p.add_argument('--trials',type=int,default=1)
    p.add_argument('--cuts',nargs='*',default=['1:-1','2:-1','0:-1','1:-1,2:-1','1:0,2:0'])
    p.add_argument('--group',action='store_true');args=p.parse_args()
    C=circuit(args.d,variant=args.variant);ret=[]
    for q in args.cuts:
        drop=[set(),set(),set()]
        for x in q.split(','):
            if not x:continue
            i,j=map(int,x.split(':'));assert 0<=i<=2 and -C[0][i]<=j<C[0][i]
            drop[i].add(j%C[0][i])
        A=cropped(C,args.d,drop,args.style,args.trials,args.group);ret.append(A);print(q,A,flush=True);gc.collect()
    path=Path(f"CROP-SPECIALIZED-{args.variant}-d{args.d}-{'group' if args.group else args.style}.json")
    path.write_text(json.dumps(dict(d=args.d,variant=args.variant,profiles=ret),indent=2)+'\n')
