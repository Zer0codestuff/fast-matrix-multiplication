"""Finite witness suite that works against every per-leaf assignment from p=2..11."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json,gzip,sys,random,math,itertools
from collections import Counter
from amplitude import load,canon
P=Path(__file__).resolve().parent
SCALE=2**20
PREC=range(2,12)
D={'A255 ternary 313','Phase-controller ternary 313'}
def rnd(n,p):
    # Return exact rounded product in units 1/SCALE. All samples are finite.
    if not n:return 0
    z=abs(n);sg=1 if n>=0 else-1
    e=z.bit_length()-1-20
    # Values needed by this verification are exact representable in the
    # SCALE unit after rounding (and certified normal before testing).
    shift=max(0,e-p+1+20)
    if not shift:return n
    m=z>>shift;rem=z-(m<<shift);half=1<<(shift-1)
    if rem>half or rem==half and m%2:m+=1
    return sg*(m<<shift)
def pair(side,g,z,target,p,T,n,seed=None,saved=None):
    a,d,c=n
    U,V,W=T
    L,R=(U,V)if side==0 else(V,U)
    k,i=divmod(g,a)
    assert (z//d!=i if side==0 else z%c!=k)
    E=Counter()
    for u,v,w in zip(L,R,W):
        if not (u[z] and w[g]):continue
        q,s=canon(v);E[q]+=s*u[z]*w[g]
    assert E[target]
    # Only relevant groups. Keep even algebraically cancelling directions:
    # distinct precisions can cause some of their bucket weights not to cancel.
    vv=[(q,[(j,x)for j,x in enumerate(q)if x])for q in E]
    h=sum(map(abs,target));pivot=next(j for j,x in enumerate(target)if x)
    M=(1<<p)+1
    t=M*(1<<(20-p))
    while t>h*SCALE:t//=2
    while 2*t<h*SCALE:t*=2
    assert h*SCALE//2<=t<=h*SCALE and t>0
    gap=2*t//M;assert gap*M==2*t
    center=round(Q(t,h));rng=random.Random(seed)
    def accept(x):
        if len(x)!=len(target)or sum(y*z for y,z in zip(target,x))!=t:return None
        a1=x[:];a2=x[:];a1[pivot]-=target[pivot];a2[pivot]+=target[pivot]
        norm=max(max(map(abs,a1)),max(map(abs,a2)))
        assert norm<2*SCALE
        if 100*norm*h>101*t:return None
        for g0,q in vv:
            y1=sum(a1[i]*v for i,v in q);y2=sum(a2[i]*v for i,v in q)
            if any(z and (abs(z)<64 or abs(z)>65504*SCALE)for z in (y1,y2)):return None
            if g0!=target and y1==y2:continue
            for b0 in PREC:
                d=rnd(y2,b0)-rnd(y1,b0)
                if d!=(gap if g0==target and b0==p else 0):return None
        return {'mid':x,'pivot':pivot,'gap':gap,'max_norm':norm}
    if saved is not None:
        w=accept(saved['mid']);assert saved==w;return w
    for attempt in range(2400):
        B=[center*y+rng.randrange(-512,513)if y else rng.randrange(-6000,6001)for y in target]
        B[pivot]+=(t-sum(z*y for z,y in zip(target,B)))*target[pivot]
        f=accept(B)
        if f is not None:return f
    return None

def generate(n,T,profile,old=None):
    m,s,p=n;U,V,W=T;out=[];fail=[]
    for mode,P0 in enumerate(profile['exact_per_output']):
      for g,d,_uniform in P0:
        h,z,total,xx=d
        L,R=(U,V)if not mode else(V,U)
        k,i0=divmod(g,m)
        RC=[canon(v)for v in R]
        def choices(j):
            E=Counter()
            for u,(q,a),w in zip(L,RC,W):
                if u[j]and w[g]:E[q]+=a*u[j]*w[g]
            return [(sum(map(abs,q)),j,a,q)for q,a in E.items()if a]
        target=min(q for h0,j,a,q in choices(z)if a==total and h0==h)
        key=f'{mode}/{g}'
        old0=old['pairs'].get(key)if old else None
        if old is not None and old0 is None:
            fail.append([mode,g]);continue
        if old0:
            z=old0['support'];target=tuple(old0['target']);total=old0['unrounded_group_sum']
            assert any(q==target and a==total for _,_,a,q in choices(z))
        def one(j,a,t):
            ary=[]
            for pr in PREC:
                b=pair(mode,g,j,t,pr,T,n,836913+10907*g+432701*mode+17187*pr+31*(j-z),
                    None if old0 is None else old0['case_by_precision'][str(pr)])
                if b is None:return []
                ary.append(b)
            return ary
        a=one(z,total,target)
        if not a and old0 is None:
            U0=itertools.chain.from_iterable(choices(j)for j in range(len(L[0]))
                    if (j//s!=i0 if mode==0 else j%p!=k))
            for h1,j,a1,t in sorted(U0,reverse=True):
                if (j,a1,t)==(z,total,target):continue
                a=one(j,a1,t)
                if a:z,total,target=j,a1,t;break
        if len(a)!=len(PREC):fail.append([mode,g]);continue
        eta=min(Q(b['gap'],2*b['max_norm'])for b in a)
        out.append((key,{'target':list(target),'support':z,'unrounded_group_sum':total,
                         'gap_floor':[eta.numerator,eta.denominator],
                         'case_by_precision':dict(zip(map(str,PREC),a))}))
    z={'pairs':dict(out),'failures':fail}
    if old is not None:assert z==old
    mins=[min((Q(*q['gap_floor'])for k,q in out if k.startswith(f'{d}/')),default=Q(0))for d in (0,1)]
    print([sum(k.startswith(f'{d}/')for k,q in out)for d in (0,1)],'pairs per p', 'failures',fail,'floor by direction',[float(x)for x in mins])
    return z

if __name__=='__main__':
    P0=json.loads((P/'amplitude.json').read_text())
    f=P/'universal_suite.json.gz'
    old=json.loads(gzip.decompress(f.read_bytes()))if '--verify' in sys.argv else None
    d={}
    for name,T,n in load():
        if name not in D:continue
        print(name,flush=True)
        d[name]=generate(n,T,P0[name],None if old is None else old[name])
    if old is None:f.write_bytes(gzip.compress(json.dumps(d,separators=(',',':')).encode(),mtime=0))
