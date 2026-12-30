#!/usr/bin/env python3
"""Exact finite proof guards, no floating point or hardware timing."""
from fractions import Fraction as Q
from collections import Counter
import itertools, math, random, json

counts=Counter()
def check(ok, label):
    assert ok, label
    counts[label]+=1

def sign(x):
    return int(x>0)-int(x<0)

def ss(a,b,r):
    if b==0 or r==0: return sign(a)
    if a==0: return sign(b)
    if sign(a)==sign(b): return sign(a)
    return sign(a)*sign(a*a-b*b*r)

def gs(c,r):
    return (r,0,r) if r<=c*c else (-c*c,2*c,r)

def cmpg(c,r,C,R):
    a,b,u=gs(c,r); A,B,v=gs(C,R)
    if b==0: return ss(a-A,-B,v)
    if B==0: return ss(a-A,b,u)
    q=A-a
    z=ss(q,B,v)
    if z<=0:
        return 1
    return ss(b*b*u-q*q-B*B*v,-2*q*B,v)

def g_floor(c,r):
    # floor of g via integer square root of (2c)^2 r when above threshold
    return r if r<=c*c else math.isqrt(4*c*c*r)-c*c

def g_ceil(c,r):
    if r<=c*c: return r
    m=4*c*c*r; q=math.isqrt(m)
    return q+int(q*q<m)-c*c

def square_ge(mu,a,z):
    # Is ((sqrt(mu)-a)_+)^2 >= z, integer z>=0?
    if z==0: return True
    b=mu-a*a-z
    return b>=0 and b*b>=4*a*a*z

def square_le(mu,a,z):
    # Is ((sqrt(mu)-a)_+)^2 <= z?
    if mu<=a*a: return True
    b=mu-a*a-z
    return b<=0 or b*b<=4*a*a*z

def fcast(mu,a):
    lo=0; hi=int(mu)+1
    while lo+1<hi:
        m=(lo+hi)//2
        if square_ge(mu,a,m): lo=m
        else: hi=m
    return lo

def good_sqrt(r,mu,k):
    return ss(r-mu-k*k,-2*k,mu)<=0 and ss(mu-r-k*k,-2*k,r)<=0

def A(d,k): return (4*d+2)*k+2*d

def algebra():
    for k in range(1,5):
        for d in range(1,5):
            a=A(d,k)
            for den in (1,2,7):
                for num in range(0,(6*a*a+1)*den, max(1,a//3)*den):
                    mu=Q(num,den)
                    f=fcast(mu,a)
                    check(square_ge(mu,a,f) and not square_ge(mu,a,f+1),"exact_floor")
                    q=math.isqrt(int(mu))
                    samples=set([0,int(mu),max(0,(q-k)**2),max(0,(q-k-1)**2),(q+k)**2,(q+k+1)**2])
                    for r in samples:
                        if good_sqrt(r,mu,k):
                            check(f<=r and square_ge(r,a-k,f) and square_le(r,a+k+1,f),"forecast_deficit")
    for c in range(0,19):
        for r in range(0,90):
            for s in range(0,90):
                # Interval guard; a floor sum >= ceil target suffices.
                # For near-equality cases use exact radical inequalities below.
                f=g_floor(c,r)+g_floor(c,s)
                G=g_ceil(c,r+s)
                if f>=G:
                    check(True,"subadditivity_separated")
                else:
                    # Since g is concave, g(r)>=r/(r+s) g(r+s),
                    # equivalently compare g(r)/r with g(r+s)/(r+s).
                    # Exact comparison of a+b sqrt(u) after multiplying.
                    if r:
                        a,b,u=gs(c,r); A0,B,v=gs(c,r+s)
                        x=a*(r+s)-A0*r; p=b*(r+s); q=B*r
                        if p==0: ok=ss(x,-q,v)>=0
                        elif q==0: ok=ss(x,p,u)>=0
                        else:
                            right=ss(-x,q,v)
                            ok=right<=0 or ss(p*p*u-x*x-q*q*v,2*x*q,v)>=0
                        check(ok,"subadditivity_ratio")
                    if s:
                        a,b,u=gs(c,s); A0,B,v=gs(c,r+s)
                        x=a*(r+s)-A0*s; p=b*(r+s); q=B*s
                        if p==0: ok=ss(x,-q,v)>=0
                        elif q==0: ok=ss(x,p,u)>=0
                        else:
                            right=ss(-x,q,v)
                            ok=right<=0 or ss(p*p*u-x*x-q*q*v,2*x*q,v)>=0
                        check(ok,"subadditivity_ratio")
    for c in range(1,45):
        for delta in (1,2,5,11):
            C=c+delta; den=4*C
            for r0 in (4*C*C,4*C*C+1, 5*C*C,9*C*C,25*C*C,100*C*C):
                for r in set([0,c*c,C*C,r0,
                              r0*(den-delta)**2//den**2,
                              r0*(den-delta)**2//den**2+1,
                              r0//2,r0-1]):
                    if cmpg(C,r,c,r0)<0:
                        check(r*den*den<r0*(den-delta)**2,"strict_shrink")

class V:
    def __init__(self,parent,depth,vs,mu):
        self.parent=parent; self.depth=depth; self.vs=vs; self.mu=mu
        self.children=[]; self.slots=[]; self.used=0; self.seen=0; self.total=0; self.rem=0
        self.ext=0; self.oldrem=None; self.segments=[]
    def __len__(self): return len(self.slots)

def make_tree(aggregate,den):
    nodes=[]; leaves={}
    def rec(parent,depth,vs):
        mu=sum(aggregate[x] for x in vs)
        v=V(parent,depth,vs,mu); nodes.append(v)
        if len(vs)<=1 or mu<=den:
            for x in vs: leaves[x]=v
        else:
            acc=0
            for i,x in enumerate(vs):
                acc+=aggregate[x]
                if 2*acc>=mu: break
            for vals in (vs[:i],vs[i:i+1],vs[i+1:]):
                if vals: v.children.append(rec(v,depth+1,vals))
        return v
    root=rec(None,0,sorted(aggregate))
    paths={}
    for x,v in leaves.items():
        p=[]
        while v is not None: p.append(v); v=v.parent
        paths[x]=p
    return root,nodes,paths

def run(laws,real,den,k):
    n=len(laws); agg=Counter()
    for row in laws:
        assert sum(w for _,w in row)==den
        for x,w in row: agg[x]+=w
    root,nodes,paths=make_tree(agg,den); root.slots=list(range(n))
    out=[None]*n
    for x in real:
        for v in paths[x]: v.total+=1; v.rem+=1
    good=True; fallback=False
    def audit_event(v):
        nonlocal good
        if not good_sqrt(v.rem,Q(v.mu,den),k): good=False
        counts["good_event_checks"]+=1
    for v in nodes: audit_event(v)
    for t,(row,x) in enumerate(zip(laws,real),1):
        affected=set(paths[x])
        for y,w in row:
            for v in paths[y]: v.mu-=w; affected.add(v)
        for v in paths[x]: v.rem-=1; v.seen+=1
        for v in affected: audit_event(v)
        if not fallback:
            leaf=paths[x][0]; plan=[]
            def request(v,minimum):
                if len(v)>=minimum: return True
                if v.parent is None: return False
                target=v.seen+fcast(Q(v.mu,den),A(v.depth,k))
                if target<minimum: return False
                add=target-len(v)
                par=v.parent
                if not request(par,par.used+add): return False
                plan.append((v,add))
                return True
            if not request(leaf,leaf.used+1):
                fallback=True
            else:
                for v,add in plan:
                    p=v.parent; c=A(v.depth,k)+k+1; delta=2*k+1
                    if good:
                        f=fcast(Q(v.mu,den),A(v.depth,k))
                        check(len(v)+add==v.seen+f and len(v)+add<=v.total,"safe_extension")
                        check(square_ge(v.rem,A(v.depth,k)-k,f) and square_le(v.rem,c,f),"actual_deficit")
                        if v.oldrem is not None:
                            check(cmpg(c+delta,v.rem,c,v.oldrem)<0,"actual_strict_trigger")
                            if v.oldrem>=4*(c+delta)**2:
                                D=4*(c+delta)
                                check(v.rem*D*D<v.oldrem*(D-delta)**2,"actual_shrink")
                    start=p.used; stop=start+add
                    check(stop<=len(p),"literal_parent_capacity")
                    positions=p.slots[start:stop]
                    check(len(positions)==add and all(out[j] is None for j in positions),"unfilled_only_transfer")
                    p.used=stop; p.segments.append((start,stop,v,len(v)))
                    v.slots.extend(positions); v.ext+=1; v.oldrem=v.rem
                loc=leaf.slots[leaf.used]; leaf.used+=1
                check(out[loc] is None,"literal_irrevocable")
                out[loc]=x
        if fallback:
            j=out.index(None); out[j]=x
        if good: check(not fallback,"no_fallback_good_prefix")
    check(sorted(out)==sorted(real),"literal_complete")
    counts["instances"]+=1
    if fallback: counts["fallback_instances"]+=1
    if not good: counts["outside_event_instances"]+=1
    if good:
        check(not fallback,"good_complete")
        for v in nodes:
            check(len(v)==v.total==v.used,"fully_partitioned_bank")
            if v.parent is not None:
                c=A(v.depth,k)+k+1; delta=2*k+1
                # 1/(-log(1-eta)) <= 1/eta and log(n)<=bit_length(n)
                bd=2+(n.bit_length()*2*(c+delta)+delta-1)//delta+4*(c+delta)**2
                check(v.ext<=bd,"extension_count")
            start=0
            for lo,hi,u,off in v.segments:
                check(lo==start and v.slots[lo:hi]==u.slots[off:off+hi-lo],"literal_virtual_interval")
                start=hi
            if v.children: check(start==len(v),"complete_virtual_intervals")
        # For each node compute all threshold crossing counts and check the
        # exact local selected-child recurrence. Restrict to actual support.
        def cross(v):
            seq=[out[j] for j in v.slots]
            diff=Counter()
            for a,b in zip(seq,seq[1:]):
                if a!=b: diff[min(a,b)]+=1; diff[max(a,b)]-=1
            r=0; tab={}
            for x in v.vs:
                r+=diff[x]; tab[x]=r
            check(r==0,"crossing_zero_tail")
            if v.children:
                tabs=[cross(u) for u in v.children]
                rec={}
                for u,data in zip(v.children,tabs): rec.update(data)
                for x,y in tab.items():
                    check(y<=max(0,len(v.segments)-1)+rec.get(x,0),"literal_crossing_recurrence")
            elif len(v.vs)==1:
                check(not any(tab.values()),"singleton_zero_crossing")
            else:
                check(len(v)<=(1+k)**2,"small_leaf_count")
            return tab
        tab=cross(root)
        vals=sorted(set(real))
        tv=sum(abs(a-b) for a,b in zip(out,out[1:]))
        integral=sum((b-a)*tab[a] for a,b in zip(vals,vals[1:]))
        check(tv==integral,"literal_threshold_integral")
        # Exact node-path sum for each cut (if cut equals a boundary, treating
        # it as belonging to its value's child can only overcount).
        for x,z in tab.items():
            p=paths[x]
            bd=sum(len(v.segments) for v in p if v.children)
            bd+=0 if len(p[0].vs)==1 else len(p[0])
            check(z<=bd,"literal_global_crossing_bound")
        counts["good_instances"]+=1
        counts["physical_positions_good"]+=n
        counts["extensions_good"]+=sum(v.ext for v in nodes)
        counts["max_extensions_one_bank"]=max(counts["max_extensions_one_bank"],max(v.ext for v in nodes))
        counts["max_crossings_observed"]=max(counts["max_crossings_observed"],max(tab.values(),default=0))

def fixtures():
    R=random.Random(1772026); D=8
    types=(((0,8),),((1,8),),((2,8),),((0,4),(1,4)),((1,2),(2,6)),((0,2),(1,2),(2,4)))
    for n in range(1,5):
        for laws in itertools.product(types,repeat=n):
            for real in itertools.product(*[tuple(x for x,w in row) for row in laws]):
                run(laws,real,D,1)
    # Exact balanced pair draws with sharply heterogeneous time laws.
    for n in (256,1024,4096,8192):
        pairs=[]; real=[]
        for i in range(n//2):
            # Different time regions have different supports.
            a=(97*i+13*(i//31))%max(2,n//16)
            b=(31*i+5*(i//43)+n//8)%max(2,n//8)
            row=((a,8),) if a==b else tuple(sorted(((a,4),(b,4))))
            pairs.extend((row,row)); real.extend((a,b) if i%2 else (b,a))
        run(pairs,real,D,1)
    # Deterministic heterogeneous point masses, both scattered and large atoms.
    for n in (1024,4096,16384):
        for mode in (0,1):
            values=list(range(n)) if mode==0 else [i//max(1,n//47) for i in range(n)]
            R.shuffle(values)
            run([((v,8),) for v in values],values,D,1)
    # Genuine independently selected outcomes, varying known discrete laws;
    # small and large guard choices exercise both safe and fallback paths.
    for n in (64,256,1024,4096):
        for trial in range(8):
            laws=[]; real=[]
            for t in range(n):
                vals=Counter()
                for j in range(8):
                    vals[(R.randrange(max(3,n//12))+17*(t//max(1,n//9)))%max(5,n//7)]+=1
                row=tuple(sorted(vals.items())); laws.append(row)
                pick=R.randrange(8)
                for v,w in row:
                    if pick<w: real.append(v); break
                    pick-=w
            run(laws,real,D,1 if trial%3==0 else 5)
    for n in (64,512,2048):
        run([((0,4),(10,4))]*n,[0]*n,D,1)
        run([((0,4),(10,4))]*n,[10]*n,D,1)

if __name__=="__main__":
    algebra()
    fixtures()
    print(json.dumps(dict(sorted(counts.items())),indent=2,sort_keys=True))
