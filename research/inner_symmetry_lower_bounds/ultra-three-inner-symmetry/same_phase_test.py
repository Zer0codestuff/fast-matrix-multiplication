#!/usr/bin/env python3
"""Check phase-chart injection and explicit 26-product 3x3 formula over F8."""
import itertools, json, collections, argparse
def mul(x,y):
    z=0
    while y:
        if y&1:z^=x
        x<<=1
        if x&8:x^=11
        y>>=1
    return z
def power(x,h):
    r=1
    for _ in range(h):r=mul(r,x)
    return r
def charts(d,k,L):
    wt=[1<<i for i in range(k-1)]+[1-(1<<(k-1))]
    H={}
    for s in itertools.product(range(d),repeat=k):
        sig=tuple(sum(w for v,w in zip(s,wt) if v==a)%L for a in range(d))
        a=s if len(set(s))>=2 else 'allzero'
        if sig in H:assert H[sig]==a
        H[sig]=a
    return dict(classes=d,length=k,modulus=L,charts=len(H))
# Strassen with output in row-major order, over F2 subset of F8.
ST=(
 ((1,0,0,1),(1,0,0,1),(1,0,0,1)),((0,0,1,1),(1,0,0,0),(0,0,1,1)),
 ((1,0,0,0),(0,1,0,1),(0,1,0,1)),((0,0,0,1),(1,0,1,0),(1,0,1,0)),
 ((1,1,0,0),(0,0,0,1),(1,1,0,0)),((1,0,1,0),(1,1,0,0),(0,0,0,1)),
 ((0,1,0,1),(0,0,1,1),(1,0,0,0)))
def build():
    ts=[];ix=(0,1,3,4)
    for x,y,z in ST:
        def emb(v):return tuple(v[ix.index(i)] if i in ix else 0 for i in range(9))
        ts.append((emb(x),emb(y),emb((z[0],z[2],z[1],z[3]))))
    for i,j,k in itertools.product(range(3),repeat=3):
        if max(i,j,k)==2:
            ts.append(tuple(tuple(int(t==a) for t in range(9)) for a in (3*i+j,3*j+k,3*k+i)))
    assert len(ts)==26
    return ts
def sig(t):
    x,y,z=t;a=next(v for v in x if v);b=next(v for v in y if v)
    return (tuple(mul(q,power(a,6)) for q in x),tuple(mul(q,power(b,6)) for q in y),tuple(mul(q,mul(a,b)) for q in z))
def check(ts):
    # Nonidentity powers of x exhaust all 7 nonzero elements.
    assert sorted(power(2,j) for j in range(7))==list(range(1,8))
    co=0
    for i,j,k in itertools.product(range(9),repeat=3):
        a,b=divmod(i,3);c,d=divmod(j,3);e,f=divmod(k,3)
        assert sum(x[i]*y[j]*z[k] for x,y,z in ts)%2==int(b==c and d==e and f==a)
        co+=1
    S=collections.Counter(map(sig,ts));assert len(S)==26
    n=0
    for a,b in itertools.product(range(1,8),repeat=2):
        diag=(a,a,b)
        mod=[mul(diag[i],power(diag[j],6)) for i,j in itertools.product(range(3),repeat=2)]
        sigs=collections.Counter(sig(tuple(tuple(mul(t,f) for t,f in zip(v,mod)) for v in x)) for x in ts)
        assert sigs==S;n+=1
    return dict(ring='F2[z]/(z³+z+1)',products=len(ts),shape=(3,3,3),phase_sizes=(2,1),equations=co,weighted_actions=n,
                chart_cases=[charts(d,k,L) for d,k,L in [(3,3,7),(4,3,8),(3,4,15),(4,4,19),(4,5,31),(3,6,63)]])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--factors',action='store_true');opt=p.parse_args()
    ts=build();m=check(ts);print(json.dumps(dict(metadata=m,factors=ts) if opt.factors else m,indent=2))
