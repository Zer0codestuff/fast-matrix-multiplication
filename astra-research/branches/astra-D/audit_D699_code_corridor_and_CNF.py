"""Finite exact replay of D699's three-block robustization and CNF mask lifts."""
from collections import Counter
from itertools import product,combinations
import json

# Two components {0,1},{2,3}, four 6-bit codewords (distance 3).
cw=lambda v: 7*(v&1)+56*(v>>1)
L=6; k=2
code={cw(v):v for v in range(4)}
states=[]
for mode in (-1,0,1,2):
    ix=[i for i in range(3) if i!=mode]
    for frozen in product(code,repeat=len(ix)):
        comp={code[w]>>1 for w in frozen}
        if len(comp)>1:continue
        for fill in range(1<<L) if mode>=0 else [0]:
            arr=[fill]*3
            for i,v in zip(ix,frozen):arr[i]=v
            packed=sum(w<<(i*L) for i,w in enumerate(arr))
            states.append((mode,packed,next(iter(comp))))
st=set(states)
comparisons=0
for a,b in combinations(states,2):
    if (a[1]^b[1]).bit_count()<=k:
        comparisons+=1
        assert a[2]==b[2]
steps=0
for x,y in [(0,1),(1,0),(2,3),(3,2)]:
    w=cw(x); v=cw(y); block=[w]*3
    for i in range(3):
        packed=lambda:sum(y<<(j*L) for j,y in enumerate(block))
        assert (-1,packed(),x>>1) in st and (i,packed(),x>>1) in st
        steps+=1
        for j in range(L):
            if (w^v)>>j&1:
                block[i]^=1<<j
                assert (i,packed(),x>>1) in st
                steps+=1
        assert (-1,packed(),x>>1) in st; steps+=1

def add(a,b,sg=1):
    r=dict(a)
    for i,x in b.items():
        r[i]=r.get(i,0)+sg*x
        if not r[i]:del r[i]
    return r
def u(i):return {i:1}
def build(cl,bits,sel):
    V=sorted(bits)
    M={v:('M',v) for v in V}
    Lt={(i,v):('L',i,v) for i,f in enumerate(cl) for v,s in f}
    T={}; mask={}
    for v in V:
        m=M[v]; d=('d',v)
        a=u(m)
        for i,c in enumerate(cl):
            for vv,s in c:
                if v==vv:a[('a',i,v)]=s
        b=add(u(m),u(d),bits[v])
        T[m]=[a,b,u('0')]
        key=('ym',v);mask[key]=bits[v]
        T[key]=[u(m),u(d),add(u(key),u('0'),-bits[v])]
    for i,c in enumerate(cl):
        for v,s in c:
            j=Lt[i,v]; d=('d',v); r=('r',i)
            a=add({j:1,('a',i,v):1},u(r),int(sel[i]==v))
            false=(1+s)//2-s*bits[v]
            b=add({j:1,('c',i):1},u(d),false)
            T[j]=[a,b,u('0')]
            for prefix,x,y,w in [('yl',j,d,false),('xw',r,j,int(sel[i]==v))]:
                key=(prefix,i,v);mask[key]=w
                T[key]=[u(x),u(y),add(u(key),u('0'),-w)]
    return T
def expand(T):
    D=Counter()
    for a,b,c in T.values():
        for (i,p),(j,q),(z,r) in product(a.items(),b.items(),c.items()):
            D[i,j,z]+=p*q*r
    return {i:x for i,x in D.items() if x}
def check(T):
    for triple in T.values():
        for f in triple:assert f and set(f.values())<=set((-1,1))
    # No exact duplicate atom (normalization over Z, exploiting unit entries).
    def normalize(triple):
        out=[];sign=1
        for f in triple:
            i=min(f,key=repr);sg=f[i];sign*=sg
            out.append(tuple(sorted(((repr(j),c*sg) for j,c in f.items()))))
        return (sign,tuple(out))
    assert len({normalize(z) for z in T.values()})==len(T)
def replay(deg):
    bits={v:int(v>0) for v in range(deg+1)}
    # Mixed signs on high-degree master, and auxiliary variables with stable truth.
    cl=[[(0,-1 if i%2 else 1),(i+1,1)]+([(1,1)] if i>=1 else [])
        for i in range(deg)]
    sel={i:(0 if i%2 else i+1) for i in range(deg)}
    T=build(cl,bits,sel); base=expand(T)
    count=0
    def verify():
        nonlocal count
        check(T);assert expand(T)==base;count+=1
    # General basis pair sharing axis 'common'. Change p axis 'ax' by c*q;
    # counterchange q opposite by -c*p.
    def shear(p,q,ax,op,c):
        assert T[p][3-ax-op]==T[q][3-ax-op]
        T[p][ax]=add(T[p][ax],T[q][ax],c)
        T[q][op]=add(T[q][op],T[p][op],-c)
        verify()
    # OR witness switch, derivative +1 for incoming slot j.
    for i in range(deg):
        if sel[i]!=0:continue
        j=('L',i,i+1); l=('L',i,0)
        mj=('xw',i,i+1);ml=('xw',i,0)
        shear(j,l,1,0,-1);shear(mj,ml,1,2,-1)
        assert T[j][1]==T[mj][1]
        shear(j,mj,0,2,1)
        shear(mj,ml,1,2,1);shear(j,l,1,0,1)
        sel[i]=i+1
        assert T==build(cl,bits,sel)
    m=('M',0);mm=('ym',0)
    for i in range(deg):
        s=dict(cl[i])[0]
        shear(m,('L',i,0),0,1,-s)
        shear(mm,('yl',i,0),0,2,-s)
    assert T[m][0]==T[mm][0]
    shear(m,mm,1,2,1)
    for i in reversed(range(deg)):
        s=dict(cl[i])[0]
        shear(mm,('yl',i,0),0,2,s)
        shear(m,('L',i,0),0,1,s)
    bits[0]=1
    assert T==build(cl,bits,sel)
    return dict(master_degree=deg,exact_tensor_and_ternary_checks=count,terms=len(T))
out=dict(toy_corridor_states=len(states),toy_close_pair_checks=comparisons,
         toy_positive_atomic_steps=steps,
         signed_CNF_shear_replays=[replay(d) for d in (1,2,5,12,31)])
print(json.dumps(out,indent=2))
