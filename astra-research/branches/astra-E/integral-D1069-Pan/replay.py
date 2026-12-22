#!/usr/bin/env python3
"""Materialize ordinary and paired mixed D1069 charts, using pinned integral leaves."""
from chart import *
from adaptive import load_prices,best_pairs
from collections import Counter
import gzip,subprocess,math
from functools import lru_cache
from importlib.util import spec_from_file_location,module_from_spec
E=H.parent
sys.path.insert(0,str(E/'integral-square'))
sys.path.insert(0,str(E/'integral-square-next'))
from square import kron
from materialize import pair_terms
from signed_uneven import fused
D=H.parents[1]/'astra-D'
DATA={x['file']:x for x in load()}
LIB=H.parents[3]/'.local/ref/FastMatrixMultiplication/schemes/results'
def pin(f):return dict(source=str(f),sha=sh(f))

def read_factors(path):
    z=json.loads(gzip.decompress(path.read_bytes()))
    s=tuple(z['shape']);N=dims(s)
    F=[]
    raw=z['factors']
    if len(raw)==3 and len(raw[0])>3:
        phase=raw
    else:phase=list(zip(*raw,strict=True))
    for a,T in enumerate(phase):
        A=np.zeros((len(T),math.prod(N[a])),dtype=np.int64)
        for t,V in enumerate(T):
            for i,c in V:A[t,i]=c
        F.append(A.reshape(len(T),*N[a]))
    return s,F
@lru_cache(None)
def leaves_public(s,r):
    n='x'.join(map(str,s))
    match=[p for p in LIB.glob(f'*/*_m{r}_*.json') if p.name.startswith(n+'_')]
    for f in match:
        z=json.loads(f.read_text())
        if z.get('z2') or not all(type(a)is int for M in 'uvw'for t in z[M]for a in t):continue
        L=tuple(z['n']);m,b,p=L
        X=[np.array(z[k],dtype=np.int64)for k in 'uvw']
        Y=[X[0].reshape(r,m,b),X[1].reshape(r,b,p),X[2].reshape(r,p,m).transpose(0,2,1)]
        return orient(Y,L,s),pin(f)
    return None

def stock_leaf(s,recipe,target):
    # s is always sorted during recursion.
    typ,*args=recipe
    if typ=='classical':return classic(s),dict(type=typ)
    if typ=='catalogue-Z':
        V=DATA[args[0]];F=parse(V)
        if F is not None:return orient(F,V['format'],s),dict(ref=V['file'],snapshot=sh(CAT))
        else:
            rr=V['rank']
            p=leaves_public(s,rr)
            if p is not None:return p
            if s==(11,11,11) and rr==872:
                f=E/'integral-square-next'/'public-11-rank872.npz'
                z=np.load(f,allow_pickle=False);U=[]
                for l in 'uvw':
                    X=np.zeros((rr,121),dtype=np.int64)
                    P=z[l+'_indptr'];I=z[l+'_indices'];N=z[l+'_numerators'];D=z[l+'_denominators']
                    assert np.all(N%D==0)
                    for i,(a,b)in enumerate(zip(P[:-1],P[1:],strict=True)):X[i,I[a:b]]=N[a:b]//D[a:b]
                    U.append(X.reshape(rr,11,11))
                return U,pin(f)
            if s==(6,8,8) and rr==266:
                U,A=leaves_public((3,4,4),38)
                V=next(z for z in DATA.values()if z['file']=='known/section2/2x2x2-r7-perminov_cr15_cn24_ZT_reduced-e498eb7.json')
                return kron(parse(V),U),dict(first=V['file'],second=A)
    if typ=='crop':
        q,rx=args;F,R=stock_leaf(tuple(q),rx,None)
        for v in set(itertools.permutations(q)):
            if all(a<=b for a,b in zip(s,v,strict=True)):
                A=orient(F,q,v)
                T=[a[:,:d[0],:d[1]]for a,d in zip(A,dims(s),strict=True)]
                r=np.logical_and.reduce([np.any(Z,axis=(1,2))for Z in T])
                return [a[r]for a in T],dict(type=typ,uncropped=q,source=R)
    if typ=='sum':
        axis,p,q,k0,k1=args;P=[list(s),list(s)]
        for cut in range(1,s[axis]):
            P[0][axis]=cut;P[1][axis]=s[axis]-cut
            if (sorted(P[0]),sorted(P[1]))!=(p,q):continue
            f,x=stock_leaf(tuple(p),k0,None);f=orient(f,p,P[0]);g,y=stock_leaf(tuple(q),k1,None);g=orient(g,q,P[1])
            A=[]
            for a,(i,j)in enumerate(((0,1),(1,2),(0,2))):
                L=np.zeros((len(f[a])+len(g[a]),s[i],s[j]),dtype=np.int64)
                L[:len(f[a]),:P[0][i],:P[0][j]]=f[a]
                L[len(f[a]):,P[0][i]if i==axis else 0:,P[0][j]if j==axis else 0:]=g[a]
                A.append(L)
            return A,dict(type=typ,axis=axis,child=[x,y])
    if typ=='product':
        u,v,k0,k1=args
        t=tuple(s[i]//u[i]for i in range(3))
        p0=tuple(sorted(u));p1=tuple(sorted(t))
        f,x=stock_leaf(p0,k0,None);g,y=stock_leaf(p1,k1,None)
        return kron(orient(f,p0,u),orient(g,p1,t)),dict(type=typ,child=[x,y])
    if typ=='prior owner replay':
        token=args[0]
        if token=='D1047':
            f=D/'verify-D1047-DPS48-all-ring-rank336-small-inner-gauges.json';z=json.loads(f.read_text());G=z['term_factors']
            A=[np.array(t,dtype=np.int64).reshape(len(t),*k)for t,k in zip(G,dims(s))]
            return A,pin(f)
        if token in ('D1070','D1071'):
            name='verify-D1070-DPS48-all-ring-8x8x12-rank528.json'if token=='D1070'else 'verify-D1071-DPS48-all-ring-8x12x12-rank720.json'
            f=D/name;z=json.loads(f.read_text());G=z['term_factors']
            A=[np.array(t,dtype=np.int64).reshape(len(t),*k)for t,k in zip(G,dims(s))]
            return A,pin(f)
        for name in ('certificate-mm'+'x'.join(map(str,s))+'-rank'+str(target)+'.json.gz',):
            f=E/'integral-rectangular'/name
            if f.exists():
                t,G=read_factors(f);return orient(G,t,s),pin(f)
    p=leaves_public(s,target)if target else None
    if p is not None:return p
    raise ValueError(f'No replay for {s} {target} {recipe!r}')
def simple(s,C,K):
    u=tuple(sorted(s))
    A,P=stock_leaf(u,K[u],C[u]);return orient(A,u,s),P
def block(M):
    return {(i,j):{k:int(a)for k,a in enumerate(M[i,j].ravel())if a}
            for i,j in itertools.product(range(M.shape[0]),range(M.shape[1]))}
def lift(M,F):
    T=[R.reshape(len(R),-1)@N.reshape(N.shape[0]*N.shape[1],-1)for R,N in zip(F,M,strict=True)]
    return [tuple({i:int(c)for i,c in enumerate(a)if c}for a in x)for x in zip(*T,strict=True)]
def dispatch(config,C,K,route=None,do_pair=True):
    layout=tuple(zip(*(spec(a,x)for a,x in enumerate(config))))
    dims0,ops=zip(*(rawmaps(config,h,layout)[:2]for h in range(48)),strict=True)
    fac=[int(C[tuple(sorted(t))])if min(t)else 0 for t in dims0]
    nx,edges=best_pairs(dims0,fac)if do_pair else (sum(fac),[])
    F=[];occ=set()
    for i,j,r,o in edges:
        assert i not in occ and j not in occ
        L,M=([block(D)for D in ops[x]]for x in (i,j))
        A=min((pair_terms(dims0[i],dims0[j],L,M,o,g)for g in itertools.product((0,1),repeat=3)),key=len)
        assert len(A)<=r
        F+=A;occ.update([i,j])
    local={}
    for i,s in enumerate(dims0):
        if i in occ or not min(s):continue
        if s not in local:local[s]=simple(s,C,K)
        F+=lift(ops[i],local[s][0])
    Y=fused([(1,z)for z in F if all(z)])
    V=[tuple({i:c*v if a==2 else v for i,v in t0}for a,t0 in enumerate(t))for c,t in Y]
    log=dict(widths=dims0,nominal_separate=sum(fac),nominal_pair=nx,edges=edges,source=SH,
             leaves=sorted([[s,len(L[0]),P]for s,(L,P)in local.items()]),actual_before_merge=len(F))
    return layout[2],V,log
def check(n,F):
    r=len(F)
    msg=[' '.join(map(str,(*n,r)))]
    for legs in F:
        for v in legs:msg.append(str(len(v))+' '+' '.join(str(i)+' '+str(c)for i,c in sorted(v.items())))
    c=subprocess.run([str(H/'check-stream.run')],input='\n'.join(msg)+'\n',text=True,check=True,capture_output=True)
    d,e,f,R,k,U,q,err,mx=map(int,c.stdout.split())
    assert (d,e,f,R,k,err,mx)==(*n,r,math.prod(n)**2,0,0)
    return dict(shape=n,rank=r,integer_ordered_coefficients=k,nonzero_updates=U,no_wrap_bound=q,mismatches=err)
def save(n,F,q0,label):
    r=len(F);p=H/f'{label}-{"x".join(map(str,n))}-m{r}.json.gz'
    Q=dict(shape=n,rank=r,detail=q0,exact=check(n,F),
        factors=[[[[i,c]for i,c in sorted(u.items())]for u in t]for t in F])
    p.write_bytes(gzip.compress((json.dumps(Q,separators=(',',':'))+'\n').encode(),mtime=0))
    return dict(file=p.name,sha=sh(p),**Q['exact'])
if __name__=='__main__':
    import math
    C,K=load_prices(48)
    from os import environ
    N=environ.get('TARGET','')
    target=tuple(sorted(map(int,N.split(',')))) if N else None
    names=sys.argv[1:]or ['adaptive-48-2-1-28.json']
    for name in names:
        z=json.loads((H/name).read_text());count=0
        r=[x for x in z["output"]if tuple(x['shape'])==target] if target else [x for x in z["output"]if x['hybrid']<=1.06*x['prior']and max(x['n'])<=28]
        for c in sorted(r,key=lambda x:(x['hybrid']-x['prior'],not x['pair_count'])):
            config=tuple(tuple(tuple(A)for A in x)for x in c['config'])
            for pairing in (True,False) if 'SAVE_BOTH' in environ else (True,):
                try:n,V,p=dispatch(config,C,K,do_pair=pairing)
                except (FileNotFoundError,ValueError)as e:print('unsupported',config,e,flush=True);continue
                print('replay',c['n'],c['prior'],len(V),p['nominal_pair'],len(p['edges']),flush=True)
                if len(V)<c['prior'] or target:
                    tag=('paired-'if pairing else 'separate-')+'D1069' if target else 'mixed-D1069'
                    print(save(n,V,dict(plan=c,ledger=p),tag),flush=True)
                count+=1
                if count>=32 and not target:break
