"""Finite exact parity/refinement fixtures with only two-old/two-new moves."""
from fractions import Fraction as Q
from itertools import product,count
from collections import Counter
import json

D=4
def unit(i,a=1):return tuple(Q(a)*(j==i) for j in range(D))
def sc(v,c):return tuple(c*a for a in v)
def ad(v,w):return tuple(a+b for a,b in zip(v,w))
def en(T):
    a,b,c=T
    return tuple(x*y*z for x,y,z in product(a,b,c))
def sumT(S):
    y=[Q(0)]*(D**3)
    for t in S.values():
        for i,v in enumerate(en(t)):y[i]+=v
    return tuple(y)
def patch(T,ax,z):
    return tuple(z if i==ax else x for i,x in enumerate(T))
def tr(T):return next(i for i,v in enumerate(T[0]) if v)
c0=unit(0);cX=unit(3)
def E(p,q,a):return (unit(p,a),unit(q),c0)
def res(i,sg):return (unit(3,sg*(1000+i)),unit(3),cX)
class Refine:
    def __init__(self,atoms):
        self.counter=count()
        self.S={next(self.counter):T for T in atoms}
        self.n=len(self.S)
        self.pool=[]
        for i in range(24):
            ij=[next(self.counter),next(self.counter)]
            self.S.update(zip(ij,(res(i,1),res(i,-1))))
            self.pool.append(ij)
        self.original=list(range(self.n)); self.peak_pool=24;self.min_pool=24
        self.T=sumT(self.S);self.moves=0
        self.dc={}
    def apply(self,old,new):
        assert len(old)==len(new)==2 and len(set(old))==2
        for i in old:del self.S[i]
        ids=[]
        for t in new:
            i=next(self.counter);self.S[i]=t;ids.append(i)
        vals=[en(t) for t in self.S.values()]
        assert len(self.S)==self.n+48 and len(set(vals))==len(vals)
        assert all(any(v) for v in vals)
        assert sumT(self.S)==self.T
        self.moves+=1
        return ids
    def split(self,i,axis,a,b,c):
        assert ad(ad(a,b),c)==self.S[i][axis]
        z=self.S[i];idx=self.pool.pop()
        self.min_pool=min(self.min_pool,len(self.pool))
        marker=patch(z,axis,unit(3,Q(11,7)))
        before=set(en(t) for t in self.S.values())
        q=11
        while en(marker) in before or en(patch(marker,axis,sc(marker[axis],-1))) in before:
            q+=1;marker=patch(z,axis,unit(3,Q(q,7)))
        opp=patch(marker,axis,sc(marker[axis],-1))
        d,e=self.apply(idx,[marker,opp])
        g,h=self.apply([i,d],[patch(z,axis,a),patch(z,axis,ad(ad(b,c),marker[axis]))])
        p,q=self.apply([h,e],[patch(z,axis,b),patch(z,axis,c)])
        return g,p,q
    def expand(self,i,axis):
        if axis==2:
            a,b,c=self.S[i]
            p=next(j for j,x in enumerate(a) if x)
            q=next(j for j,x in enumerate(b) if x)
            assert sum(bool(x) for x in a)==sum(bool(x) for x in b)==1 and c==c0
            self.dc.setdefault((p,q),[]).append((i,a[p]*b[q]))
            return
        vals=self.S[i][axis]
        assert all(vals[j] for j in range(3)) and not vals[3]
        for j in self.split(i,axis,*(unit(k,vals[k]) for k in range(3))):
            self.expand(j,axis+1)
    def compress(self,p,q,L):
        S=sum(a for _,a in L)
        if len(L)==3 and S:
            ids=[i for i,a in L]; a,b,c=[a for i,a in L]
            mark=(unit(p,Q(17,19)),unit(q),cX)
            while en(mark) in [en(t) for t in self.S.values()]:
                mark=(ad(mark[0],unit(p,Q(1,19))),unit(q),cX)
            assert any(mark[0])
            eps=mark[0][p]
            tagged=(unit(p,a+b+0),unit(q),ad(c0,sc(cX,eps/(a+b)))) if a+b else mark
            opp=(sc(mark[0],-1),mark[1],mark[2])
            i,j=self.apply(ids[:2],[tagged,opp])
            w,e=self.apply([i,ids[2]],[E(p,q,S),mark])
            zz=self.apply([j,e],[res(len(self.pool),1),res(len(self.pool),-1)])
            self.pool.append(zz)
        elif len(L)==2:
            u0=Q(5,23)
            while u0==S-u0 or not S-u0:u0+=Q(1,23)
            self.apply([i for i,a in L],[E(p,q,u0),E(p,q,S-u0)])
        else:
            assert len(L)==3 and S==0
            i,j,k=[i for i,a in L];a,b,c=[a for i,a in L]
            for z in count(1):
                t=Q(z,97);w=a+b-t
                if len({t,w,c})<3 or not w or w==1 or c==1:continue
                if not t+c-1 or t+c-1 in (1,w):continue
                break
            else:raise AssertionError
            i,j=self.apply([i,j],[E(p,q,t),E(p,q,w)])
            i,k=self.apply([i,k],[E(p,q,1),E(p,q,t+c-1)])
            j,k=self.apply([j,k],[E(p,q,2),E(p,q,-3)])
    def go(self):
        for i in self.original:self.expand(i,0)
        assert len(self.dc)==9
        for (p,q),L in self.dc.items():self.compress(p,q,L)
        return tuple(sorted(en(t) for t in self.S.values()))
def matrix(r,Q0=False):
    a=[(1,4,7),(1,5,11),(1,7,13)]
    b=[(1,3,7),(2,5,11),(-3,7,13)]
    a=[tuple(Q(x) for x in z)+(Q(0),) for z in a[:r]]
    b=[tuple(Q(x) for x in z)+(Q(0),) for z in b[:r]]
    if Q0:
        a[0]=ad(a[0],sc(a[1],3)); b[1]=ad(b[1],sc(b[0],-3))
    P=[(a,b,c0) for a,b in zip(a,b)]
    for p,q in product(range(3),repeat=2):
        vs=[a[p]*b[q] for a,b,c in P]
        assert len(set(vs))==r and all(vs), (p,q,vs)
    return P
out=[]
for r in (2,3):
    A=Refine(matrix(r)); B=Refine(matrix(r,True))
    assert A.T==B.T
    assert A.go()==B.go()
    out.append(dict(q=r,case='even' if r%2==0 else 'odd_with_zero_slices',
        fixed_tape_count=A.n+48,elementary_atomic_checks=A.moves+B.moves,
        smallest_reservoir_pair_count=min(A.min_pool,B.min_pool),
        canonical_end_reservoir_size=len(A.pool),dictionary_rays=len(A.dc)))
print(json.dumps(out,indent=2))
