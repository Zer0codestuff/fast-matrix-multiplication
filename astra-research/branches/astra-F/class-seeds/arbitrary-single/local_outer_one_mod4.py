#!/usr/bin/env python3
"""Affine one-exterior slice test, using possible kernels mod the native slices."""
from local_outer_mod4_obstruction import *

def affine(S,R,J):
    IX=set(bits(J));rr=[];UU=[]
    for m in range(3):
        r,U=basis2([S[i][m] for i in IX]);rr.append(r);UU.append(U)
    E2=E1=0
    for i,j,k in product(range(16),repeat=3):
        v=(i>=rr[0])+(j>=rr[1])+(k>=rr[2]);l=1<<((i*16+j)*16+k)
        if v==1:E1|=l
        if v>=2:E2|=l
    G=E1|E2
    T=[tuple(apply(U,x) for U,x in zip(UU,t)) for t in S]
    F=dyad_apply(R,UU)&G
    for i in IX:
        for m in range(3):
            u=list(T[i]);x=S[i][m];w=0
            for k in range(rr[m],16):
                p=sum((UU[m][j]>>k)&1 for j in bits(x))
                assert not p%2
                if p&2:w|=1<<k
            u[m]=w;F^=rank1(*u,shape)&E1
    P={};D=[]
    def reduce(x):
        y=x&E2
        while y:
            j=y.bit_length()-1
            if j not in P:return x
            x^=P[j];y=x&E2
        return x
    for i,t in enumerate(T):
        if i in IX:continue
        X=list(t)
        for m in range(3):
            for j in range(16):
                X[m]=1<<j
                z=reduce(rank1(*X,shape)&G)
                if z&E2:P[(z&E2).bit_length()-1]=z
                elif z:D.append(z)
            X[m]=t[m]
    F=reduce(F)
    if F&E2:return None
    return rr,T,list(system_cols(D).values()),F,E1
def test(S,R,J,samples=None):
    U=affine(S,R,J)
    if U is None:return {'blocked':'exterior-two'}
    IX=set(bits(J));rr,T,D,F,E1=U
    data=[]
    for m in range(3):
        a,b=(m+1)%3,(m+2)%3;d=16-rr[m]
        K0=rr[a]*rr[b]
        def mat(a0,b0):return sum(b0<<(rr[b]*j) for j in bits(a0))
        L=system_cols(xor_words(mat(T[i][a],T[i][b]) for i in IX if T[i][m]>>k&1) for k in range(rr[m]))
        assert len(L)==rr[m]
        piv=sorted(L,reverse=True)
        def reduce(x):
            for j in piv:
                if x>>j&1:x^=L[j]
            return x
        M=[]
        for k in range(rr[m],16):
            p=[]
            for j,l in product(range(rr[a]),range(rr[b])):
                Q=[0]*3;Q[a]=j;Q[b]=l;Q[m]=k
                p.append((Q[0]*16+Q[1])*16+Q[2])
            M.append(tuple(p))
        def unpack(x):
            return tuple(reduce(sum(((x>>h)&1)<<i for i,h in enumerate(L))) for L in M)
        F0=unpack(F);D0=sorted(set(unpack(x) for x in D)-{(0,)*d})
        # At minimum, variation can only affect the span of its row values.
        E=system_cols(y for x in D0 for y in x)
        piv2=sorted(E,reverse=True)
        def fixed(x):
            for h in piv2:
                if x>>h&1:x^=E[h]
            return x
        lo=len(system_cols(fixed(x) for x in F0))
        q=10-rr[m]
        if lo>q:return {'blocked':'fixed-column-space','mode':m,'rank':lo,'q':q,'prior':data}
        qj=[]
        for v in range(1,1<<d):
            u=tuple(bits(v));rhs=xor_words(F0[k] for k in u)
            if not rhs:qj.append(v);continue
            if member(system_cols(xor_words(t[k] for k in u) for t in D0),rhs):qj.append(v)
        qj=set(qj);qj.add(0)
        data.append((m,len(E),len(D0),len(qj),d-q,lo))
        if len(qj)<1<<(d-q):return {'blocked':'possible-kernel-size','mode':m,'prior':data}
        if len(qj)<1<<d:
            cache=set()
            def extension(U):
                if len(U)==1<<(d-q):return True
                root=tuple(sorted(U))
                if root in cache:return False
                cache.add(root)
                for z in qj-U:
                    if any((z^u)<z for u in U):continue
                    V={z^u for u in U}
                    if V<=qj and extension(U|V):return True
                return False
            if not extension({0}):return {'blocked':'no-linear-kernel','mode':m,'prior':data}
    return {'blocked':False,'prior':data}
def main(args):
    F=H/args.file
    J=json.loads(F.read_text())['not_blocked']
    if args.sample:J=Random(args.seed).sample(J,min(args.sample,len(J)))
    if args.isotopes:
        assert not args.sample
        W,perm=orbits(J,args.name)
        print('isotopy representatives',len(W),'seeds',len(perm),flush=True)
    else:W=[(j,(j,)) for j in J]
    S=read(args.name);R=residual(S,shape,goal);t0=time.monotonic();ct=Counter();out=[]
    filename=F.stem+f'_one_out_{args.sample}_{args.seed}'+('_isotopes' if args.isotopes else '')
    cp=H/(filename+'.journal.jsonl')
    done={}
    if cp.exists():
        for l in cp.read_text().splitlines():
            try:x=json.loads(l)
            except json.JSONDecodeError:continue # skip a torn write
            done[x[0]]=x[1]
    with cp.open('a') as f:
        for j,(k,orb) in enumerate(W):
            if k in done:r=done[k]
            else:
                r=test(S,R,k)
                print(json.dumps((k,r),separators=(',',':')),file=f,flush=True)
            ct[r['blocked']]+=len(orb)
            if not r['blocked']:out.extend(orb)
            if args.sample or j%20==19:print(j+1,k,r,dict(ct),round(time.monotonic()-t0,1),flush=True)
    (H/(filename+'.json')).write_text(json.dumps({'counts':ct,'not_blocked':out},separators=(',',':'))+chr(10))
    print(len(J),dict(ct),'sec',round(time.monotonic()-t0,1),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('file');p.add_argument('--name',default='AT47');p.add_argument('--sample',type=int,default=0);p.add_argument('--seed',type=int,default=201)
    p.add_argument('--isotopes',action='store_true')
    main(p.parse_args())
