from fractions import Fraction as Q
from itertools import product
from random import Random
from collections import Counter
import json

D=3
def e(i):return tuple(Q(k==i) for k in range(D))
Z=e(0); X=e(1); Y=e(2)
def vscale(s,x):return tuple(s*a for a in x)
def plus(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return plus(x,vscale(-1,y))
def change(t,i,x):return t[:i]+(x,)+t[i+1:]
def scale(s,t):return change(t,2,vscale(s,t[2]))
def tkey(t):return tuple(a*b*c for a,b,c in product(*t))
zero=(Q(0),)*(D**3)
def valid(t):return tkey(t)!=zero
def ratio(a,b):
    s=a[next(i for i,x in enumerate(b) if x)]/next(x for x in b if x)
    assert a==vscale(s,b)
    return s

class Blocked(Exception): pass
class Tape:
    def __init__(self,atoms):
        self.keys=set(map(tkey,atoms))
        assert zero not in self.keys and len(self.keys)==len(atoms)
        self.count=len(atoms)
        self.hist=[]
    def shear(self,t,u,common,axis,k):
        # Normalize the *actual* common factor, not just its projective ray.
        other=3-common-axis
        same=ratio(u[common],t[common])
        u=change(change(u,common,t[common]),axis,vscale(same,u[axis]))
        t1=change(t,axis,plus(t[axis],vscale(k,u[axis])))
        u1=change(u,other,sub(u[other],vscale(k,t[other])))
        a,b,c,d=map(tkey,[t,u,t1,u1])
        assert a!=b and a in self.keys and b in self.keys
        assert plus(a,b)==plus(c,d)
        if {a,b}=={c,d}:return
        if c==zero or d==zero or c==d or (self.keys-{a,b})&{c,d}:raise Blocked
        assert not {a,b}&{c,d}
        assert all(q.denominator==1 for row in (a,b,c,d) for q in row)
        self.hist.append((t1,u1,common,axis,-k))
        self.keys=(self.keys-{a,b})|{c,d}
        assert len(self.keys)==self.count
    def mark(self):return set(self.keys),len(self.hist)
    def erase(self,mark):
        self.keys,n=mark
        self.hist=self.hist[:n]
    def invert(self,trace):
        for op in reversed(trace):self.shear(*op)
    def resize(self,t,h):
        if h in (-1,1):return scale(h,t)
        self.shear(t,scale(-1,t),0,2,1-h)
        return scale(h,t)
    def move_pair(self,t,h,axis,common,new):
        # Negative sign is placed in changing axis; carrier common normalization is by shear().
        ratio_h=ratio(h[common],t[common])
        oldneg=change(t,axis,vscale(-1,t[axis]))
        u=change(change(h,common,t[common]),axis,vscale(ratio_h,h[axis]))
        k=ratio(sub(new,t[axis]),u[axis])
        other=3-axis-common
        u1=change(u,other,sub(u[other],vscale(k,t[other])))
        self.shear(t,u,common,axis,k)
        self.shear(oldneg,u1,common,axis,-k)
        assert tkey(h) in self.keys
        return change(t,axis,new)

def addC(s,c):return (X,Z,vscale(s,c))
def example(repair):
    C=plus(X,vscale(2,Y))  # deliberately mixed C, independent of c0
    helper=addC(1,Z)
    main=addC(1,plus(Z,vscale(2,C)))
    donor=(X,Y,C)
    rail=(Z,Z,Z)
    atoms=[helper,scale(-1,helper),main,scale(-1,main),donor,rail]
    T=Tape(atoms)
    before=T.mark()
    q=T.move_pair(helper,donor,2,0,plus(Z,C))
    q=T.move_pair(q,rail,2,1,C)
    reverse=T.hist[:]
    if repair:
        main=T.resize(main,Q(7))
        moved=T.move_pair(main,q,2,0,vscale(Q(7),plus(Z,C)))
        T.invert(reverse)
        T.resize(moved,Q(1,7))
    else:
        moved=T.move_pair(main,q,2,0,plus(Z,C))
        try:T.invert(reverse)
        except Blocked:return {'forbidden_literal_collision_reproduced':True,'steps_before_block':len(T.hist)}
        raise AssertionError('unscaled inverse should collide')
    after=(before[0]-{tkey(scale(h,addC(1,plus(Z,vscale(2,C))))) for h in (1,-1)})|{tkey(scale(h,addC(1,plus(Z,C)))) for h in (1,-1)}
    assert T.keys==after
    return {'repaired_total_steps':len(T.hist),'transported_C_is_mixed':True}

def split_axis(axis, vals):
    common=(axis+1)%3
    F=lambda c: change((X,X,X),axis,c)
    x1,x2,x3=vals
    x=plus(plus(x1,x2),x3)
    assert any(x)
    tag=vscale(23,Z)
    mid=plus(tag,sub(x,x1))
    T=Tape(list(map(F,(x,tag,vscale(-1,tag)))))
    count=0; zero_skips=0
    # Deliberately include endpoint-zero first delta and cancellation pairs in vals.
    for u,v,du in ((x,tag,sub(x1,x)),(mid,vscale(-1,tag),sub(x2,mid))):
        if not any(du):
            zero_skips+=1
            continue
        w=vscale(47,du)
        w1=sub(w,du)
        T.keys.update({tkey(F(w)),tkey(F(vscale(-1,w)))})
        T.count+=2
        assert len(T.keys)==T.count and zero not in T.keys
        old=len(T.hist)
        T.shear(F(u),F(w),common,axis,Q(1,47))
        T.shear(F(v),F(w1),common,axis,Q(-1,46))
        assert len(T.hist)==old+2
        # Independently reverse both, then replay each forward transition via inverse of inverse.
        after=set(T.keys)
        inv=list(T.hist[-2:])
        T.invert(inv)
        T.invert(T.hist[-2:])
        assert T.keys==after
        T.keys.remove(tkey(F(w)));T.keys.remove(tkey(F(vscale(-1,w))))
        T.count-=2
        count+=2
    assert T.keys==set(map(tkey,map(F,vals)))
    return count, zero_skips

def main():
    report=Counter()
    for i in range(3):
        for vals in ((vscale(5,X),vscale(2,Y),vscale(-2,Y)), (vscale(2,X),vscale(5,X),vscale(-3,X)),(X,Y,plus(X,vscale(-2,Y)))):
            m,z=split_axis(i,vals)
            report['split_and_inverse_fixtures']+=1
            report['zero_delta_algebraic_noops']+=z
            report['verified_forward_elementary_transfer_edges']+=m
    rng=Random(731)
    for it in range(240):
        common,axis=rng.sample(range(3),2)
        other=3-axis-common
        vec=lambda:tuple(Q(rng.randrange(-4,5)) for _ in range(D))
        while True:
            ping=change((vec(),vec(),vec()),common,plus(Z,X))
            pong=change((vec(),vec(),vec()),common,plus(Z,X))
            if valid(ping) and valid(pong) and not tkey(pong) in {tkey(ping),tkey(scale(-1,ping))}:break
        scale_pin=rng.choice((1,2,-1,-2,3))
        new=plus(ping[axis],vscale(scale_pin,pong[axis]))
        if not any(new) or new==vscale(-1,ping[axis]):continue
        pin_alt=change(ping,axis,new)
        extras=[pin_alt] # makes s=1 illegal in exact all cases, excluding a rare old collision
        if tkey(pin_alt) in set(map(tkey,(ping,scale(-1,ping),pong))):continue
        T=Tape([ping,scale(-1,ping),pong]+extras)
        for denominator in (1,3,7,11,101,103,107):
            mark=T.mark()
            try:
                # Scale via the nonchanging, unshared axis in the factor representatives.
                temp=T.resize(ping,Q(denominator))
                want=pin_alt
                if other==2:want=change(want,2,vscale(Q(denominator),want[2]))
                elif axis==2:
                    temp=change(change(temp,axis,ping[axis]),other,vscale(Q(denominator),ping[other]))
                    want=change(want,other,vscale(Q(denominator),want[other]))
                else:
                    # Common canonical factor is restored by moving the scalar away from it.
                    temp=change(change(temp,common,ping[common]),other,vscale(Q(denominator),ping[other]))
                    want=change(want,other,vscale(Q(denominator),want[other]))
                p=T.move_pair(temp,pong,axis,common,want[axis])
            except Blocked:
                T.erase(mark)
                report['finite_scale_collisions_rejected']+=1
                continue
            assert tkey(p)==tkey(want) and tkey(scale(-1,want)) in T.keys
            assert tkey(pong) in T.keys and tkey(pin_alt) in T.keys
            report['generic_pair_transports']+=1
            break
        else: raise AssertionError('deterministic scale atlas exhausted')
    out=dict(report)
    out.update(example(False))
    out.update(example(True))
    out['full_dense_rational_coefficients_per_edge']=D**3
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
