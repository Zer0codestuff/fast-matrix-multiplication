"""Standard-library exact replay for the exponential carrier gap."""
from collections import Counter
import json
import random

def fwht(v):
    v=list(v)
    b=1
    while b<len(v):
        for j in range(0,len(v),2*b):
            for k in range(j,j+b):
                x,y=v[k],v[k+b]
                v[k],v[k+b]=x+y,x-y
        b*=2
    return v

def parity(x):
    return x.bit_count()&1

def spectrum(m,c,t,f):
    N=1<<m
    q=N//2
    n=c*q+t
    L=sum(f)
    d=L-2*n+c
    assert d>=0 and f[0]==0
    W=fwht(f)
    assert W==[sum(v*((-1)**parity(a&x)) for a,v in enumerate(f))
                for x in range(N)] if m<=5 else True
    weight=[(L-w)//2 for w in W]
    e=[0]+[w-n for w in weight[1:]]
    assert min(e)>=0 and sum(e)==q*d+t
    fe=fwht(e)
    assert all(f[a]==c-d+(sum(e)-fe[a])//q for a in range(1,N))
    assert all((sum(e)-fe[a])%q==0 for a in range(1,N))
    g=[0]+[x-c for x in f[1:]]
    G=fwht(g)
    assert sum(g)==2*t+d
    assert G[0]==2*t+d and G[1:]==[d-2*x for x in e[1:]]
    assert sum(x*x for x in G)==N*sum(x*x for x in g)
    assert sum(x*x for x in g)>=sum(g)
    assert all(sum(e[x] for x in range(N) if x>>h&1)*2==(f[1<<h]-c+d)*q
               for h in range(m))
    return d,weight,e,G

def verify_half(m,c):
    N=1<<m
    q=N//2
    n=c*q+q//2
    rows=[]
    channels=[[] for _ in range(m)]
    for _ in range(c):
        start=len(rows)-1
        for s in range(1,N):
            rows.append(tuple(s>>j&1 for j in range(m)))
        for h in range(m):
            p=1<<h
            channels[h].append([(start+p,2)])
            channels[h].extend([(start+s+p,2),(start+s,-2)]
                               for s in range(1,N) if not s&p)
    start=len(rows)
    rows.extend(tuple([1]+[1-2*(z>>j&1) for j in range(m-1)]) for z in range(q))
    for h in range(m):
        mask=(q-1) if h==0 else (1<<(h-1))
        for z in range(q):
            u=z^mask
            if z<u:
                a=rows[start+z][h]
                channels[h].append([(start+z,a),(start+u,a if h==0 else -a)])
    assert len(rows)==2*n-c
    for h,cs in enumerate(channels):
        assert len(cs)==n
        vals=Counter()
        live=set()
        for i,terms in enumerate(cs):
            for pos,coef in terms:
                assert pos not in live
                live.add(pos)
                for j,a in enumerate(rows[pos]):
                    vals[j,i,i]+=a*coef
        assert {k:v for k,v in vals.items() if v}=={(h,i,i):2 for i in range(n)}
    return m*m*n*n

def native_puncture(m,c,t):
    N=1<<m
    q=N//2
    n=c*q+t
    q_s=c+int(t>0)
    d,w,e,G=spectrum(m,c,t,[0]+[q_s]*(N-1))
    tests=0
    b=(2*t)//q
    for h in range(m):
        p=1<<h
        a=q_s
        # Complete subset dictionary, first n independent channels repeated as needed.
        forms=[r for _ in range(q_s) for r in range(1,N)]
        channels=[]
        for j in range(q_s):
            o=j*(N-1)-1
            channels.append([o+p])
            channels.extend([o+r,o+(r^p)] for r in range(1,N) if not r&p)
        channels=channels[:n]
        assert len(channels)==n
        assert len({i for C in channels for i in C})==sum(map(len,channels))
        assert all((forms[C[0]]^(forms[C[1]] if len(C)>1 else 0))==p for C in channels)
        u=min((x for x in range(N) if x&p),key=lambda x:e[x])
        on=[bool(parity(u&r)) for r in forms]
        assert sum(on)==w[u]
        assert all(sum(on[i] for i in C)==1 for C in channels)
        outer=sum(len(C)==2 for C in channels)
        assert outer>=n-e[u]-a
        for v in range(N):
            if v&p: continue
            s0=sum(not yes and parity(v&r) for r,yes in zip(forms,on))
            s1=sum(yes and parity(v&r) for r,yes in zip(forms,on))
            r0=sum(parity(v&forms[next(i for i in C if not on[i])])
                   for C in channels if len(C)==2)
            r1=sum(parity(v&forms[next(i for i in C if on[i])]) for C in channels)
            assert r0==r1
            slack=d-c+a
            assert s0-2*slack<=r0<=s1
            assert w[u^v]-w[u]==s0-s1
            assert e[u^v]<=5*d+2*b
            tests+=1
    assert 4*t*(q-t)<=18*q*d*d+(20*t+(8*b-2)*q)*d+8*b*t
    return tests,m*m*n*n

def foil(m,c):
    q=1<<(m-1)
    N=2*q
    x=random.Random(c+10*m).randint(1,N-1)
    f=[0]+[c+parity(a&x) for a in range(1,N)]
    d,w,e,G=spectrum(m,c,q//2,f)
    assert d==0 and max(e)==q//2
    assert (max(e)>2)==(m>=4)
    return N-1

def integer_thresholds():
    checks=[]
    for m in (4,8,12,20,32,64,128):
        q=1<<(m-1)
        lo=0
        hi=q
        while lo<hi:
            d=(lo+hi)//2
            if 18*d*d+16*d+4>=q: hi=d
            else: lo=d+1
        assert 18*lo*lo+16*lo+4>=q
        assert not lo or 18*(lo-1)**2+16*(lo-1)+4<q
        checks.append([m,lo])
    return checks

half=[verify_half(m,c) for m in range(2,10) for c in range(4)]
native=[native_puncture(m,c,t) for m in range(2,8) for c in (0,1,2)
        for t in (0,1,(1<<(m-2)),(1<<(m-1))-1) if c or t]
print(json.dumps({
    'exact_signed_half_cases':len(half),
    'exact_signed_half_coefficients':sum(half),
    'exact_native_fixture_cases':len(native),
    'native_fixture_coefficients':sum(x[1] for x in native),
    'native_rank_and_support_puncture_cases':sum(x[0] for x in native),
    'distance_tight_affine_spectrum_positions':sum(foil(m,c) for m in range(2,12) for c in (0,2,7)),
    'half_residue_finite_excess_lower':integer_thresholds()
},sort_keys=True,indent=2))
