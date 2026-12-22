from fractions import Fraction as Q
from itertools import product
from collections import Counter
import json

D=4
DC=10
def unit(i): return tuple(Q(i==j) for j in range(D))
def cunit(i): return tuple(Q(i==j) for j in range(DC))
def va(u,v): return tuple(a+b for a,b in zip(u,v))
def vs(c,v): return tuple(c*a for a in v)
def nzd(v): return next((a for a in v if a), Q(0))
def part(x,i,v): return x[:i]+(v,)+x[i+1:]
def scale(x,s): return part(x,2,vs(s,x[2]))
def tkey(x):
    fac=tuple(nzd(v) for v in x); assert all(fac),x
    return tuple(vs(1/d,v) for d,v in zip(fac,x))+(fac[0]*fac[1]*fac[2],)
def tval(x):
    return tuple(a*b*c for a,b,c in product(*x))
def total(xs):
    return tuple(map(sum,zip(*(tval(x) for x in xs))))
def rat(u,v):
    lam=u[next(i for i,a in enumerate(v) if a)]/nzd(v)
    assert vs(lam,v)==u,(u,v)
    return lam
def rc(h,x,k):
    z=rat(h[k],x[k]); a=(k+1)%3
    return part(part(h,k,x[k]),a,vs(z,h[a]))
def safe(items):
    keys=[tkey(x) for x in items]
    return len(keys)==len(set(keys))

class State:
    def __init__(self,items):
        self.items=dict(items)
        self.log=[]
        self.scope=Counter()
        assert safe(self.items.values())
    def atom(self,k): return self.items[k]
    def shear(self,i,j,x,y,common,axis,parameter,topic):
        assert i!=j and common!=axis and parameter
        a=self.items[i]; b=self.items[j]
        b=rc(b,a,common)
        other=3-common-axis
        # Audit via independently applying supplied common-leg normalization and elementary formula.
        def kset(v):return {tkey(u) for u in v}
        a2=part(a,axis,va(a[axis],vs(parameter,b[axis])))
        b2=part(b,other,va(b[other],vs(-parameter,a[other])))
        assert kset((a2,b2))==kset((x,y)), ('not elementary',topic)
        assert total((a,b))==total((x,y))
        if kset((a,b))==kset((x,y)): return
        assert not kset((a,b)) & kset((x,y))
        assert safe([v for k,v in self.items.items() if k not in (i,j)]+[x,y]), ('collision',topic)
        self.log.append((i,j,self.items[i],self.items[j],x,y,common,axis,parameter,topic))
        self.items[i]=x; self.items[j]=y; self.scope[topic]+=1
    def move(self,i,j,common,axis,parameter,topic):
        a,b=self.items[i],rc(self.items[j],self.items[i],common)
        other=3-common-axis
        a2=part(a,axis,va(a[axis],vs(parameter,b[axis])))
        b2=part(b,other,va(b[other],vs(-parameter,a[other])))
        self.shear(i,j,a2,b2,common,axis,parameter,topic)
    def gauge(self,i,x):
        assert tkey(self.items[i])==tkey(x)
        self.items[i]=x
    def show(self,p):
        x,y=[self.items[i] for i in p]
        assert tkey(scale(x,-1))==tkey(y)
        return x
    def pair_gauge(self,p,x):
        self.gauge(p[0],x);self.gauge(p[1],scale(x,-1))
    def pair_scale(self,p,x,topic):
        old=self.show(p)
        if tkey(old)==tkey(x): return
        if tkey(scale(old,-1))==tkey(x):
            self.items[p[0]], self.items[p[1]]=self.items[p[1]], self.items[p[0]]
            return
        r=tkey(x)[-1]/tkey(old)[-1]
        assert tkey(scale(old,r))==tkey(x)
        self.pair_gauge(p,old)
        self.move(*p,0,2,1-r,topic)
        self.pair_gauge(p,x)
    def pair_shift(self,p,h,common,axis,increment,topic):
        if not nzd(increment): return
        fr=self.show(p)
        # Write the negative member with its sign in the shifting leg.
        neg=part(fr,axis,vs(-1,fr[axis]))
        self.gauge(p[1],neg)
        hfr=rc(self.items[h],fr,common)
        l=rat(increment,hfr[axis])
        anew=part(fr,axis,va(fr[axis],increment))
        # The parameter is recoverable from the common-leg-normalized representatives.
        self.move(p[0],h,common,axis,l,topic)
        self.move(p[1],h,common,axis,-l,topic)
        self.pair_gauge(p,anew)
    def reset_from_generated(self,p,canonical,target,planner):
        # Build a valid canonical->target route against the *current* ordinary tape.
        tmp=State(self.items); tmp.items[p[0]]=canonical;tmp.items[p[1]]=scale(canonical,-1)
        assert safe(tmp.items.values())
        planner(tmp,p,target)
        assert tkey(tmp.items[p[0]])==tkey(self.items[p[0]])
        # Invert the exact trace with original input reps at every step.
        for i,j,x,y,x2,y2,k,a,l,topic in reversed(tmp.log):
            # Reconstruct the fixed shared-leg reps used in the forward elementary formula.
            f=x; g=rc(y,x,k)
            oth=3-k-a
            ff=part(f,a,va(f[a],vs(l,g[a])))
            gg=part(g,oth,va(g[oth],vs(-l,f[oth])))
            self.gauge(i,ff);self.gauge(j,gg)
            self.shear(i,j,x,y,k,a,-l,'inverse '+topic)

eA=eB=unit(0)
eC=cunit(0)
Z=(eA,eB,eC)
def dirshift(S,p,axis,target,common,names,topic):
    start=S.show(p)[axis]
    todo=va(target,vs(-1,start))
    for k in (range(D) if target[0] else (1,2,3,0)):
        c=todo[k]
        S.pair_shift(p,names[k],common,axis,vs(c,unit(k)),topic)
def senda(S,p,target):
    dirshift(S,p,0,target,1,['Z','A1','A2','A3'],'A bank')
def sendb(S,p,target):
    dirshift(S,p,1,target,0,['Z','B1','B2','B3'],'B bank')
def cast0(S,p,target,helper):
    # All temporary magnitudes are deterministic rationals chosen to avoid the fixture's finite bad set.
    f0=S.show(p); e=Q(1,101)
    S.pair_scale(p,scale(Z,e),'temporary scale')
    a,b,c=target
    sendb(S,p,b)
    if a!=eA:
        h0=S.show(helper)
        eta=Q(1,1009)
        S.pair_scale(helper,scale(Z,eta),'temporary scale')
        senda(S,helper,a)
        S.pair_shift(p,helper[0],2,0,a,'portable A through C')
        S.pair_shift(p,'Z',2,0,vs(-1,eA),'portable A through C')
        senda(S,helper,eA)
        S.pair_scale(helper,h0,'return helper')
    # Known independent lab core C directions r_i have support e_i, i=1,2,3.
    for j in range(1,4):
        if not c[j]:continue
        h0=S.show(helper)
        eta=Q(1,1013)
        S.pair_scale(helper,scale(Z,eta),'temporary scale')
        ce=S.atom('H'+str(j))
        senda(S,helper,ce[0])
        S.pair_shift(helper,'H'+str(j),0,2,vs(eta,cunit(j)),'learn C from current tape')
        S.pair_shift(helper,'Z',1,2,vs(-eta,eC),'remove C tag')
        senda(S,helper,a)
        S.pair_shift(p,helper[0],0,2,vs(e*c[j],cunit(j)),'portable C through A')
        senda(S,helper,ce[0])
        S.pair_shift(helper,'Z',1,2,vs(eta,eC),'restore C tag')
        S.pair_shift(helper,'H'+str(j),0,2,vs(-eta,cunit(j)),'unlearn C')
        senda(S,helper,eA)
        S.pair_scale(helper,h0,'return helper')
    if c[0] != 1:
        h0=S.show(helper)
        S.pair_scale(helper,scale(Z,Q(1,1019)),'temporary scale')
        senda(S,helper,a)
        S.pair_shift(p,helper[0],0,2,vs(e*(c[0]-1),eC),'retarget C tag')
        senda(S,helper,eA)
        S.pair_scale(helper,h0,'return helper')
    S.pair_scale(p,target,'requested output scale')
    assert all(tkey(S.atom(i))==tkey(x) for i,x in zip(p,[target,scale(target,-1)]))

def local_transfer(S,left,right,p,helper,axis,delta):
    if not nzd(delta): return
    pair0=S.show(p)
    x=S.atom(left); target=part(x,axis,vs(31,delta))
    planner=lambda st,k,t:cast0(st,k,t,helper)
    planner(S,p,target)
    common=(axis+1)%3
    # Install equal representatives of the fixed factors across the fiber.
    def fiberform(i):
        old=S.atom(i); k=tkey(old)[-1]/tkey(x)[-1]
        u=vs(k*nzd(x[axis])/nzd(old[axis]),old[axis])
        S.gauge(i,part(x,axis,u))
    fiberform(right)
    S.move(left,p[0],common,axis,Q(1,31),'transfer to first slot')
    S.move(right,p[0],common,axis,Q(-1,31),'transfer from second slot')
    S.reset_from_generated(p,pair0,target,planner)

def fixture(axis):
    items={}
    # Paid arms have fresh independent C-star directions outside canonical C.
    items['Z']=Z
    for j in range(1,4):
        items['A'+str(j)]=(unit(j),eB,cunit(3+j))
        items['B'+str(j)]=(eA,unit(j),cunit(6+j))
        # Existing word terms all have original, independent C and no reserved A/B direction.
        a=va(vs(j+2,unit(1)),va(vs(j+3,unit(2)),vs(2*j+1,unit(3))))
        b=va(vs(j+4,unit(1)),va(vs(2*j+1,unit(2)),vs(j+2,unit(3))))
        items['H'+str(j)]=(a,b,cunit(j))
    p=('split+','split-'); don=('don+','don-'); help=('help+','help-')
    for ns,mag in ((p,117),(don,223),(help,337)):
        items[ns[0]]=scale(Z,mag);items[ns[1]]=scale(Z,-mag)
    x=tuple(va(vs(2+i,ui(1)),va(vs(5+i,ui(2)),vs(2*i+3,ui(3)))) for i,ui in enumerate((unit,unit,cunit)))
    items['X']=x
    S=State(items)
    def f0(v):return part(x,axis,v)
    uaxis=(unit,unit,cunit)[axis]
    d=f0(vs(71,uaxis(0)))
    cast0(S,p,d,help)
    v1=vs(x[axis][1],uaxis(1)); v2=vs(x[axis][2],uaxis(2)); v3=vs(x[axis][3],uaxis(3))
    delta1=va(v1,vs(-1,x[axis]))
    local_transfer(S,'X',p[0],don,help,axis,delta1)
    # Reinstall exact common representatives before reading the fiber vectors.
    def fibre(i):
        a=S.atom(i)
        f=tkey(a)[-1]/tkey(x)[-1]
        w=vs(f*nzd(x[axis])/nzd(a[axis]),a[axis])
        S.gauge(i,f0(w))
    fibre(p[0]);fibre(p[1])
    delta2=va(v2,vs(-1,S.atom(p[0])[axis]))
    local_transfer(S,p[0],p[1],don,help,axis,delta2)
    for i,v in zip(('X',p[0],p[1]),(v1,v2,v3)):
        assert tkey(S.atom(i))==tkey(f0(v)),(i,S.atom(i),f0(v))
    assert total(S.items.values())==total(items.values())
    assert len(S.items)==len(items)
    for i in set(items)-{'X',*p}:
        assert tkey(S.items[i])==tkey(items[i]),i
    return {'split_axis':axis,'moves':len(S.log),'rank_one_terms_fixed_count':len(items),'monomial_equations':D*D*DC,'roles':dict(S.scope)}

if __name__=='__main__':
    out={'positive_elementary_replay_only':True,'exact_rational':True,'cases':[fixture(j) for j in range(3)]}
    print(json.dumps(out,indent=2,sort_keys=True))
