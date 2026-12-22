"""Finite exact Fraction check of generic arithmetic masks and high-degree mode move."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json

class Chart:
    def __init__(self):
        self.X={};self.Y={};self.V=set();self.lat=set();self.seen=0;self.occ={}
        self.eqs=[]
    def label(self,k):
        self.seen+=1
        return (k,self.seen)
    def master(self,v):
        self.V.add(v)
        m=('M',v);d=('d',v);self.lat.add(m)
        self.Y[m,d]=(v,1)
        return m,d
    def yocc(self,L,d,v,coef=1):
        m,d0=self.master(v);self.lat.add(L);self.Y[L,d]=(v,coef)
        r=self.label('tie')
        if d==d0:
            self.X[r,L]=1;self.X[r,m]=-coef
        else:
            T=self.label('bridge');self.lat.add(T)
            self.Y[T,d]=1;self.Y[T,d0]=1
            self.X[r,T]=(v,coef)
            self.X[r,L]=-1;self.X[r,m]=-coef
    def equation(self,linear,bilin,rhs=0,mode=None):
        d=self.master(mode)[1] if mode else self.label('equation')
        r=self.label('arithmetic')
        self.eqs.append((r,d,rhs))
        for c,x in linear:
            L=self.label('linear')
            self.yocc(L,d,x)
            self.X[r,L]=c
        for c,x,y in bilin:
            L=self.label('product')
            self.yocc(L,d,y)
            self.X[r,L]=(x,c)
            dp=self.label('read')
            self.Y[L,dp]=1
            B=self.label('negative-read')
            self.yocc(B,dp,x,coef=-c)
            self.X[r,B]=1
        if mode:
            s=self.label('slack');L=self.label('gate')
            self.yocc(L,d,mode)
            self.X[r,L]=(s,-1)
            dp=self.label('slack-read')
            self.Y[L,dp]=1
            B=self.label('negative-slack-read')
            self.yocc(B,dp,s,coef=1)
            self.X[r,B]=1
            self.occ.setdefault(mode,[]).append(L)
            return s
    def value(self,x,A):
        if isinstance(x,tuple):return A[x[0]]*x[1]
        return Q(x)
    def evaluate(self,A):
        x={k:self.value(v,A) for k,v in self.X.items()}
        y={k:self.value(v,A) for k,v in self.Y.items()}
        return x,y
    def tail(self,A):
        x,y=self.evaluate(A);res=Counter();ys={}
        for (i,c),v in y.items():
            if v:ys.setdefault(i,[]).append((c,v))
        for (r,i),v in x.items():
            if v:
                for c,z in ys.get(i,[]):res[r,c]+=v*z
        return {k:v for k,v in res.items() if v}
    def tape(self,A):
        x,y=self.evaluate(A);T={}
        for a in self.lat:T[a]=[{('A',a):Q(1)},{('B',a):Q(1)},{'central':Q(1)}]
        for (r,a),v in x.items():
            if v:T[a][0]['outerA',r]=v
            if isinstance(self.X[r,a],tuple):
                key=('xmask',r,a)
                T[key]=[{('outerA',r):Q(1)},{('B',a):Q(1)},add({key:Q(1)},{'central':-v})]
        for (a,d),v in y.items():
            if v:T[a][1]['outerB',d]=v
            if isinstance(self.Y[a,d],tuple):
                key=('ymask',a,d)
                T[key]=[{('A',a):Q(1)},{('outerB',d):Q(1)},add({key:Q(1)},{'central':-v})]
        assert all(f for z in T.values() for f in z)
        return T

def add(A,B,c=1):
    r=dict(A)
    for i,x in B.items():
        r[i]=r.get(i,Q(0))+c*x
        if not r[i]:del r[i]
    return r
def expand(T):
    D=Counter()
    for a,b,c in T.values():
        for (i,p),(j,q),(z,r) in product(a.items(),b.items(),c.items()):
            D[i,j,z]+=p*q*r
    return {i:x for i,x in D.items() if x}
def shear(T,p,q,ax,op,c):
    assert T[p][3-ax-op]==T[q][3-ax-op]
    T[p][ax]=add(T[p][ax],T[q][ax],c)
    T[q][op]=add(T[q][op],T[p][op],-c)
    assert all(f for z in T.values() for f in z)

def run(n):
    C=Chart()
    initial={'g':Q(0),'h':Q(0),'m':Q(0),'q0':Q(0),'q1':Q(1)}
    C.equation([(1,'g'),(-1,'m')],[])
    C.equation([(1,'h'),(-1,'m')],[])
    C.equation([(1,'q0'),(1,'q1')],[],1)
    C.equation([],[(1,'q0','q1')])
    mode_ars=[]
    for mode in ('g','h'):
        for i in range(n):
            x=(mode,'x',i);y=(mode,'y',i);z=(mode,'z',i)
            initial[x]=Q(i+1,2*i+5);initial[y]=Q(3*i-2,i+1)
            initial[z]=initial[x]*initial[y]
            # z - x*y = mode*slack
            slack=C.equation([(1,z)],[(-1,x,y)],mode=mode)
            initial[slack]=Q(0)
            mode_ars.append((x,y,z,slack))
    tail=C.tail(initial)
    for r,d,w in C.eqs:assert tail.get((r,d),0)==w
    base=C.tape(initial); T=expand(base)
    opened=dict(initial);opened.update(g=Q(1),h=Q(1),m=Q(1))
    assert C.tail(opened)==tail
    target=C.tape(opened);assert expand(target)==T
    naive=sum(base[k]!=target[k] for k in base)
    expchecks=0
    for A in (base,target):
        for mode,occ in C.occ.items():
            key=('M',mode);mk=('ymask',key,('d',mode))
            for j in occ:
                shear(A,key,j,0,1,1)
                assert expand(A)==T;expchecks+=1
                shear(A,mk,('ymask',j,('d',mode)),0,2,1)
                assert expand(A)==T;expchecks+=1
    keys={i for i in base if base[i]!=target[i]}
    assert expand({k:base[k] for k in keys})==expand({k:target[k] for k in keys})
    width=len(keys)
    # Update x in a free group, changing exactly its one affected slack.
    x,y,z,s=mode_ars[-1]
    opened2=dict(opened);opened2[x]+=Q(7,11)
    opened2[s]=opened2[z]-opened2[x]*opened2[y]
    assert C.tail(opened2)==tail
    a,b=C.tape(opened),C.tape(opened2)
    loc={k for k in a if a[k]!=b[k]}
    assert expand({k:a[k] for k in loc})==expand({k:b[k] for k in loc})
    invalid=dict(opened);invalid[x]+=Q(5,13)
    assert C.tail(invalid)!=tail
    return dict(gating_copies_per_mode=n,raw_mode_changed_terms=naive,
                exposed_mode_packet=width,free_variable_packet=len(loc),
                exact_intermediate_tensor_checks=expchecks,malformed_free_edit_rejected=True)
out=[run(n) for n in (1,3,7,18,33)]
assert len({x['exposed_mode_packet'] for x in out})==1
assert len({x['free_variable_packet'] for x in out})==1
print(json.dumps(out,indent=2))
