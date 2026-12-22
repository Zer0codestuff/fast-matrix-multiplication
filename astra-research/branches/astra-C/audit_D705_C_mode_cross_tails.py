"""Independent direct exact arithmetic of D705; no D generator imported."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product

def add(A,B,c=1):
    out=dict(A)
    for k,v in B.items():
        out[k]=out.get(k,0)+c*v
        if not out[k]:del out[k]
    return out

class Chart:
    def __init__(self):
        self.lp=set();self.X={};self.Y={};self.tests={}
        self.Xstars=set();self.Ystars=set();self.master={}
        self.gcopy=[];self.keys=0
    def new(self,kind):
        self.keys+=1
        return kind,self.keys
    def latent(self,kind):
        L=self.new(kind);self.lp.add(L);return L
    def Yput(self,L,d,z,star=False):
        if z:self.Y.setdefault(L,{})[d]=z
        if star:self.Ystars.add((L,d))
    def Xput(self,r,L,z,star=False):
        if z:self.X.setdefault(r,{})[L]=z
        if star:self.Xstars.add((r,L))
    def walk(self,v,z):
        P=self.latent('M');d=self.new('d');self.master[v]=(P,d,z)
        self.Yput(P,d,z,True)
    def occ(self,v,d,sign=1,reader=None,mode=False):
        P,d0,z=self.master[v];v0=sign*z
        L=self.latent('L');t=self.new('tie')
        self.Yput(L,d,v0,True)
        if reader is not None:self.Yput(L,reader,1)
        if d==d0:
            self.Xput(t,L,1);self.Xput(t,P,-sign)
            self.tests[t,d]=0
            if reader is not None:self.tests[t,reader]=1
            if mode:self.gcopy.append((P,L,d,sign))
        else:
            assert not mode
            T=self.latent('bridge');self.Yput(T,d,1);self.Yput(T,d0,1)
            self.Xput(t,T,v0,True);self.Xput(t,L,-1);self.Xput(t,P,-sign)
            self.tests[t,d]=self.tests[t,d0]=0
            if reader is not None:self.tests[t,reader]=-1
        return L
    def equation(self,products,linears,mode=None):
        d=self.master[mode][1] if mode is not None else self.new('test')
        r=self.new('eq')
        for x,y,sign,is_mode in products:
            c=self.new('read')
            L=self.occ(y,d,sign,reader=c,mode=is_mode)
            self.Xput(r,L,self.master[x][2],True)
            B=self.occ(x,c,-1);self.Xput(r,B,1)
            self.tests[r,c]=0
        for z,sign in linears:self.Xput(r,self.occ(z,d,sign),1)
        self.tests[r,d]=0
    def verify(self):
        for r,v in self.X.items():
            accum={}
            for L,x in v.items():accum=add(accum,self.Y.get(L,{}),x)
            want={c:x for (h,c),x in self.tests.items() if h==r and x}
            assert accum==want, (r,accum,want)
        for v,(P,d,z) in self.master.items():
            assert self.Y.get(P,{})==({d:z} if z else {})
    def tape(self):
        A={x:{x:1} for x in self.lp}
        for r,v in self.X.items():
            for x,z in v.items():A[x][r]=z
        Z={ x:[A[x],add({x:1},self.Y.get(x,{})),{'center':1}] for x in self.lp}
        for r,L in self.Xstars:
            k='xmask',r,L
            Z[k]=[{r:1},{L:1},add({k:1},{'center':1},-self.X.get(r,{}).get(L,0))]
        for L,d in self.Ystars:
            k='ymask',L,d
            Z[k]=[{L:1},{d:1},add({k:1},{'center':1},-self.Y.get(L,{}).get(d,0))]
        return Z
    def expose(self,T):
        for M,L,d,sg in self.gcopy:
            # Add sg * occurrence A to master A (tie coefficient -sg+sg=0).
            T[M][0]=add(T[M][0],T[L][0],sg)
            T[L][1]=add(T[L][1],T[M][1],-sg)
            a,b=('ymask',M,d),('ymask',L,d)
            T[a][0]=add(T[a][0],T[b][0],sg)
            T[b][2]=add(T[b][2],T[a][2],-sg)
        return T

def exact(T):
    R=Counter()
    for a,b,c in T.values():
        assert a and b and c
        for x,y,z in product(a,b,c):R[x,y,z]+=a[x]*b[y]*c[z]
    return {i:x for i,x in R.items() if x}

def build(h,mode,edited=None):
    C=Chart()
    C.walk('g',Q(mode));C.walk('g_check',Q(mode))
    for j in range(h):
        x,y=Q(-j-1,2*j+3), Q(2*j+5,j+7)
        z=x*y
        if edited==j: x+=Q(7,11)
        slack=x*y-z if mode else Q(0)
        for name,value in [('x',x),('y',y),('z',z),('s',slack)]:C.walk((name,j),value)
    C.equation([], [('g',1),('g_check',-1)])
    for j in range(h):
        C.equation([(('x',j),('y',j),1,False),(('s',j),'g',-1,True)],[(('z',j),-1)],'g')
    C.verify()
    return C

for h in (1,3,7,30,61):
    C0,C1,C2=build(h,0),build(h,1),build(h,1,0)
    T0,T1,T2=C0.tape(),C1.tape(),C2.tape()
    z=exact(T0);assert exact(T1)==z==exact(T2)
    prep0,prep1=C0.expose(C0.tape()),C1.expose(C1.tape())
    assert exact(prep0)==z==exact(prep1)
    dif=lambda a,b:sum(a[k]!=b[k] for k in a)
    assert dif(prep0,prep1)==12 and dif(T1,T2)==16
    print(f"{h} gated equations: {len(T0)} terms; unexposed mode changes {dif(T0,T1)}, exposed just {dif(prep0,prep1)}; one variable/slack edit {dif(T1,T2)}; all formal tails and tensors exact")
