from fractions import Fraction as Q
from collections import Counter, defaultdict
from itertools import product
import json

def E(*pairs):return {j:Q(s) for j,s in pairs if s}
def e(j):return E((j,1))
def times(s,u):return {j:x*s for j,x in u.items() if x*s}
def add(u,v):
    return {j:x for j in u.keys()|v.keys() if (x:=u.get(j,0)+v.get(j,0))}
def sub(u,v):return add(u,times(-1,v))
def put(t,k,v):return t[:k]+(v,)+t[k+1:]
def scale(s,t):return put(t,2,times(s,t[2]))
def tkey(t):
    return tuple(sorted(((a,b,c),x*y*z) for (a,x),(b,y),(c,z) in product(*(u.items() for u in t))))
def ray(u):
    i=min(u)
    return tuple(sorted(times(1/u[i],u).items()))
def ratio(u,v):
    if not u:return 0
    s=u[min(v)]/v[min(v)]
    assert u==times(s,v)
    return s
def rank(V):
    basis={}
    for v in V:
        while v:
            i=min(v)
            if i not in basis:
                basis[i]=times(1/v[i],v)
                break
            v=sub(v,times(v[i],basis[i]))
    return len(basis)

class Invalid(Exception):pass
class T:
    def __init__(self,terms):
        self.keys={tkey(t):t for t in terms}
        self.n=len(terms)
        self.trace=[]
        assert len(self.keys)==self.n and () not in self.keys
    def move(self,a,b,common,axis,s):
        assert s in (-1,1)
        other=3-common-axis
        t=ratio(b[common],a[common])
        b=put(put(b,common,a[common]),other,times(t,b[other]))
        c=put(a,axis,add(a[axis],times(s,b[axis])))
        d=put(b,other,sub(b[other],times(s,a[other])))
        assert all(x.denominator==1 for t in (a,b,c,d) for z in t for x in z.values())
        return self.edge(a,b,c,d,common,axis,s)
    def edge(self,a,b,c,d,k,l,s):
        A,B,C,D=map(tkey,(a,b,c,d))
        assert A in self.keys and B in self.keys and A!=B
        assert add(dict(A),dict(B))==add(dict(C),dict(D))
        if {A,B}=={C,D}:return c,d
        if not C or not D or C==D or (self.keys.keys()-{A,B})&{C,D}:raise Invalid()
        assert not {A,B}&{C,D}
        del self.keys[A],self.keys[B]
        self.keys[C],self.keys[D]=c,d
        self.trace.append((c,d,k,l,-s))
        assert len(self.keys)==self.n
        return c,d
    def double_stock(self,rep,amp):
        assert rep[2]==e(0)
        pos=put(rep,2,times(amp,rep[2]))
        neg=put(pos,1,times(-1,pos[1]))
        self.move(pos,neg,0,2,1)
    def shift_stock_pair(self,rep,amp,carrier,k,l,want):
        other=3-k-l
        pos=put(rep,other,times(amp,rep[other]))
        neg=put(pos,l,times(-1,pos[l]))
        shift=ratio(sub(want,rep[l]),carrier[l])
        same=ratio(carrier[k],pos[k])
        donor=put(put(carrier,k,pos[k]),other,times(same,carrier[other]))
        out,changed=self.move(pos,donor,k,l,shift)
        self.move(neg,changed,k,l,-shift)
        rep=put(rep,l,want)
        assert tkey(out)==tkey(scale(amp,rep))
        assert tkey(carrier) in self.keys
        return rep

def build(p):
    old=[(e(1),e(1),e(1)),(e(2),e(2),e(2))]
    center=(e(0),e(0),e(0))
    Aids=range(1,3+2*p)
    Bids=range(1,3+3*p)
    Aarms={i:(e(i),e(0),e(3+4*p+i)) for i in Aids}
    Barms={j:(e(0),e(j),e(6+6*p+j)) for j in Bids}
    PQRU=[]
    aux=[]
    for g in range(p):
        a,u=(e(3+2*g+i) for i in range(2))
        b,x,y=(e(3+3*g+i) for i in range(3))
        c,v,w,t=(e(3+4*g+i) for i in range(4))
        PQRU.append(((u,b,v),(a,x,c),(a,y,w),(a,add(b,x),t)))
        aux.extend(((a,u),(b,x,y),(c,v,w,t)))
    reserve=[scale(s,center) for j in range(p) for s in (Q(11+2*j),Q(-11-2*j))]
    plain=old+[center,*Aarms.values(),*Barms.values(),*(a for z in PQRU for a in z)]+reserve
    A=T(plain)
    stats=Counter()
    for j,(P,S,R,U) in enumerate(PQRU):
        a,x,c=S; u,b,v=P; _,y,w=R
        P_a=Aarms[min(a)]
        for exponent in range(3,14):
            before=dict(A.keys);m=len(A.trace)
            try:
                rep=center;amp=Q(11+2*j)
                for _ in range(exponent):
                    A.double_stock(rep,amp)
                    amp*=2
                for donor,k,l,want in ((P_a,1,0,add(e(0),a)),(center,1,0,a),(S,0,2,add(e(0),c)),(center,1,2,c),
                                        (U,0,1,add(e(0),add(b,x))),(S,0,1,add(e(0),b)),(P_a,0,1,b)):
                    rep=A.shift_stock_pair(rep,amp,donor,k,l,want)
                assert rep==(a,b,c)
                plus,_=A.move(put(rep,0,times(amp,a)),P,1,0,1)
                plus,_=A.move(plus,S,2,1,1)
                minus=put(rep,1,times(-amp,b))
                A.move(minus,R,0,2,1)
            except Invalid:
                A.keys=before
                A.trace=A.trace[:m]
                stats.update(finite_rejects=1)
                continue
            stats.update(safe_pair_carrier_calls=7,arming_gates=3,live_doublings=exponent)
            break
        else: raise AssertionError('dyadic tail exhausted')
    for k in range(3):
        fibers=defaultdict(list)
        for t in A.keys.values():
            fibers[ray(t[k])].append(t)
        for g in fibers.values():
            for j in range(3):
                if k!=j:
                    assert rank([t[j] for t in g])==len(g)
                    stats.update(Def2_independent_fiber_leg_tests=1)
    reduced=[u for u in plain if tkey(u) not in set(map(tkey,reserve))]
    assert len(reduced)==len(plain)-2*p
    def tensor(atoms):
        z={}
        for t in atoms:z=add(z,dict(tkey(t)))
        return z
    assert tensor(A.keys.values())==tensor(reduced)
    arm_edges=len(A.trace)
    for op in list(reversed(A.trace)):A.move(*op)
    assert set(A.keys)==set(map(tkey,plain))
    return dict(p=p,count=A.n,forward_edges=arm_edges,inverse_edges=len(A.trace)-arm_edges,**stats)

def transfer(axis,q):
    common=(axis+1)%3
    other=3-axis-common
    E0,E1,E2=e(0),e(1),e(2)
    F=lambda v:put((E0,E0,E0),axis,v)
    u=F(add(E1,E2));v=F(add(times(-2,E1),E2))
    delta=add(E2,times(2,E1))
    w=put(F(delta),other,times(q,E0))
    neg=put(w,other,times(-q,E0))
    D=T([u,v,w,neg])
    up,wm=D.move(u,w,common,axis,1)
    vp,wback=D.move(v,wm,common,axis,-1)
    assert tkey(wback)==tkey(w)
    assert tkey(up)==tkey(F(add(u[axis],delta)))
    assert tkey(vp)==tkey(F(sub(v[axis],delta)))
    assert len(D.trace)==2
    for op in list(reversed(D.trace)):D.move(*op)
    assert set(D.keys)==set(map(tkey,(u,v,w,neg)))
    return dict(vary=axis,q=q,exact_integral_unit_steps=len(D.trace))

if __name__=='__main__':
    print(json.dumps(dict(arms=[build(p) for p in (1,2,5)],transfers=[transfer(k,q) for k in range(3) for q in (11,44,832)]),indent=2,sort_keys=True))
