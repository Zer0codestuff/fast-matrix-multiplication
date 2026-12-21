#!/usr/bin/env python3
"""Exact F2 two-order white-box witnesses and cross-mark certificate replay."""
from dataclasses import dataclass
from itertools import combinations, permutations, product
import random

def bits(x):
    while x:
        z=x&-x;yield z.bit_length()-1;x^=z

def xp(values):
    x=0
    for v in values:x^=v
    return x

def act(v,M):
    return xp(M[i]for i in bits(v))

def compose(M,N):
    return tuple(act(v,N)for v in M)

class Span:
    def __init__(self):self.d={};self.mark=[]
    def reduce(self,v):
        h=0
        while v:
            p=v.bit_length()-1
            if p not in self.d:break
            w,a=self.d[p];v^=w;h^=a
        return v,h
    def push(self,v,w=None):
        v,h=self.reduce(v)
        if not v:return False,h
        j=len(self.mark);self.d[v.bit_length()-1]=(v,h^(1<<j));self.mark.append(w)
        return True,h
    def kernel(self,n):
        for j in range(n):
            if j in self.d:continue
            u=1<<j
            for p,(r,a) in sorted(self.d.items()):
                if (r&u).bit_count()%2:u^=1<<p
            yield u

@dataclass
class AP:
    order:tuple
    dims:dict
    layers:tuple
    sizes:tuple
    u:int
    v:int
    def eval(self,word):
        t=self.u
        for j,a in enumerate(self.order):
            t=act(t,self.layers[j][word[a]])
        return (t&self.v).bit_count()%2

def freeze(A,fix):
    order=[]; layers=[]; dims={};sizes=[A.sizes[0]];start=A.u
    for j,a in enumerate(A.order):
        if a in fix:
            M=A.layers[j][fix[a]]
            if layers:
                layers[-1]=tuple(compose(L,M)for L in layers[-1])
                sizes[-1]=A.sizes[j+1]
            else:
                start=act(start,M);sizes[0]=A.sizes[j+1]
        else:
            order.append(a);layers.append(A.layers[j]);dims[a]=A.dims[a];sizes.append(A.sizes[j+1])
    return AP(tuple(order),dims,tuple(layers),tuple(sizes),start,A.v)

def diag_sum(L):
    if len(L)==1:return L[0]
    Q=L[0];assert all(A.order==Q.order and A.dims==Q.dims for A in L)
    offsets=[];sizes=[]
    for j in range(len(Q.order)+1):
        o=0;s=[]
        for A in L:s.append(o);o+=A.sizes[j]
        offsets.append(s);sizes.append(o)
    mats=[]
    for j,a in enumerate(Q.order):
        mats.append(tuple(tuple(v<<h for A,h in zip(L,offsets[j+1])for v in A.layers[j][k])
                          for k in range(Q.dims[a])))
    return AP(Q.order,Q.dims,tuple(mats),tuple(sizes),
              xp(A.u<<h for A,h in zip(L,offsets[0])),xp(A.v<<h for A,h in zip(L,offsets[-1])))

def single(A):
    rows=[(A.u,())] if A.u else []
    for j,a in enumerate(A.order):
        N=Span();S=[]
        for v,w in rows:
            for k,M in enumerate(A.layers[j]):
                q=act(v,M);z=w+(k,)
                if N.push(q,z)[0]:S.append((q,z))
        rows=S
    for v,w in rows:
        if (v&A.v).bit_count()%2:return dict(zip(A.order,w))
    return None

def compare(A,B,counters):
    assert A.dims==B.dims
    if A.order==B.order:return single(diag_sum([A,B]))
    cur=[(A.u,())] if A.u else []
    if not cur:return single(B)
    for j,a in enumerate(A.order):
        N=Span();S=[];pref=A.order[:j+1]
        for v,w in cur:
            for k,M in enumerate(A.layers[j]):
                q=act(v,M);z=w+(k,)
                new,h=N.push(q,z)
                if new:
                    S.append((q,z));continue
                counters[0]+=1
                fixes=[dict(zip(pref,t))for t in [z]+[N.mark[i]for i in bits(h)]]
                s=single(diag_sum([freeze(B,u)for u in fixes]))
                if s is not None:
                    counters[1]+=1
                    for u in fixes:
                        full=u|s
                        if A.eval(full)!=B.eval(full):return full
                    raise AssertionError('failed prefix relation must expose a full word')
        cur=S
    for v,w in cur:
        fix=dict(zip(A.order,w))
        if A.eval(fix)!=B.eval(fix):return fix
    return None

def trace(order,widths,trans=False):
    start=widths[-1];before=start
    sizes=[start*start];layers=[];dims={}
    for a,q in zip(order,widths):
        p=before;mats=[]
        for v in range(p*q):
            i,j=divmod(v,q)
            if trans:assert p==q;i,j=j,i
            mats.append(tuple(1<<(z*q+j)if k==i else 0
                              for z in range(start)for k in range(p)))
        layers.append(tuple(mats));dims[a]=p*q;sizes.append(start*q);before=q
    u=xp(1<<(start*i+i)for i in range(start))
    return AP(order,dims,tuple(layers),tuple(sizes),u,u)

def raw_coords(A,labels):
    return [dict(zip(labels,t))for t in product(*(range(A.dims[x])for x in labels))]

def image_probes(A,B,held,counts):
    basis=raw_coords(A,held)
    target=[a for a in A.order if a not in held]
    S=Span();out=[]
    while True:
        for h in S.kernel(len(basis)):
            PA=diag_sum([freeze(A,basis[i])for i in bits(h)])
            PB=diag_sum([freeze(B,basis[i])for i in bits(h)])
            w=compare(PA,PB,counts)
            if w is None:continue
            v=xp(1<<i for i,t in enumerate(basis)if A.eval(t|w)^B.eval(t|w))
            assert (v&h).bit_count()%2 and S.push(v)[0]
            out.append(w);break
        else:break
    # Independently evaluate every coordinate word of the fixture.
    for w in raw_coords(A,target):
        v=xp(1<<i for i,t in enumerate(basis)if A.eval(t|w)^B.eval(t|w))
        assert not S.reduce(v)[0]
    return out

def empirical(A,B,marks_A,marks_B,counts):
    panels=[]
    for a,b in product(marks_A,marks_B):
        held=tuple(sorted({a,b})); probes=image_probes(A,B,held,counts)
        panels.extend((held,w)for w in probes)
    def fun(T,mark,wrong):
        census=dict()
        for m in mark:
            V=Span()
            for held,w in panels:
                if m not in held:continue
                for v in raw_coords(T,[j for j in held if j!=m]):
                    t=w|v
                    val=xp(1<<k for k in range(T.dims[m])if wrong(t|{m:k})^T.eval(t|{m:k}))
                    V.push(val)
            census[m]=len(V.mark)
        return tuple(census.values())
    R=lambda T,shift:lambda word:T.eval(word)^int(all(x==(i+shift)%4 for i,x in word.items()))
    y=R(A,1);z=R(B,2)
    f,g=fun(A,marks_A,y),fun(B,marks_B,y)
    h,j=fun(A,marks_A,z),fun(B,marks_B,z)
    assert max(f)<=1 and max(g)>1 and max(h)>1 and max(j)<=1
    print('exact shortlist cross-panel comparison',len(panels),'probes; corruption on F',f,g,'and on G',h,j)

def random_census():
    R=random.Random(61081); counts=[0,0]; orders=[(0,1,2,3),(2,3,1,0)]
    C=0
    def gen(o):
        w=3;d={i:2+(i%2)for i in o}
        return AP(o,d,tuple(tuple(tuple(R.randrange(1<<w)for _ in range(w))for _ in range(d[i]))
                            for i in o),(w,)*(len(o)+1),R.randrange(1<<w),R.randrange(1<<w))
    for i in range(40):
        A,B=map(gen,orders)
        w=compare(A,B,counts)
        h=any(A.eval(u)!=B.eval(u)for u in raw_coords(A,A.order))
        assert h==(w is not None)
        if w is not None:assert A.eval(w)!=B.eval(w)
        C+=1
    print('arbitrary two-order F2 products checked exhaustively',C,'relations',counts[0],'failed',counts[1])

def order_fixture():
    def canon(o):
        j=o.index(min(o));o=o[j:]+o[:j]
        return min(o,o[:1]+o[:0:-1])
    E=tuple(range(6));orders=[(0,)+v for v in permutations(range(1,6))if (0,)+v==canon((0,)+v)]
    n=0
    for G in orders:
        if G==E:continue
        for A,B in product([{E[i],E[i+3]}for i in range(3)],[{G[i],G[i+3]}for i in range(3)]):
            if A&B:continue
            assert any(canon(tuple(x for x in E if x not in (a,b)))!=
                       canon(tuple(x for x in G if x not in (a,b)))for a,b in product(A,B))
            n+=1
    assert n==210
    print('six-label disjoint far pairs, relative orders checked',n)

if __name__=='__main__':
    random_census();order_fixture()
    o=tuple(range(6));counts=[0,0]
    A=trace(o,(2,)*6);G=trace((0,2,4,5,3,1),(2,)*6)
    B=trace(o[::-1],(2,)*6,trans=True)
    assert compare(A,B,counts) is None
    print('reverse-transpose ordinary cycles recognized equal; checked relations',counts[0])
    empirical(A,G,(0,3),(1,4),counts)
    print('cumulative exact white-box relations',counts[0], 'failed-cover witnesses',counts[1])
if __name__=='__main__':
    o=tuple(range(6));different_widths=[0,0]
    X=trace(o,(2,3,2,3,2,3));Y=trace(o,(3,2,3,2,3,2))
    assert X.dims==Y.dims=={i:6 for i in o}
    empirical(X,Y,(0,3),(1,4),different_widths)
    print('alternating rectangular widths discriminated with identical raw dimensions')
if __name__=='__main__':
    counts=[0,0]
    P=trace(tuple(range(7)),(2,)*7)
    Q=trace((0,2,1,4,6,3,5),(2,)*7)
    empirical(P,Q,(0,3),(0,4),counts)
    print('overlapping hidden far labels exercised genuine common-site panels')
