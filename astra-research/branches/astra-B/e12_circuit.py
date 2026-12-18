"""E12 executable exact rational circuit with sparse fill and additive compression."""
from collections import Counter, defaultdict,deque
from fractions import Fraction as F
from functools import cache
from itertools import product, permutations, combinations
from pathlib import Path
import ast, gzip, hashlib, json, random, sys
from e12_fused_basis import fused

HERE=Path(__file__).parent
E=HERE.parent/'astra-E'

class N:
 def __init__(self,C,x):self.C=C;self.x=x
 def __neg__(self):return N(self.C,-self.x)
 def __add__(self,v):
    if not isinstance(v,N):
       if v==0:return self
       raise TypeError(v)
    return self.C.add(self,v)
 __radd__=__add__
 def __sub__(self,v):return self+-v
 def __mul__(self,v):return self.C.scale(self,v)
 __rmul__=__mul__
 def __truediv__(self,v):return self*(1/F(v))
 def __eq__(self,v):return self.x==(v.x if isinstance(v,N) else v)

class Tape:
 def __init__(self,n):
    self.n=n;self.code=[None]*(n+1);self.defs={};self.zero=N(self,0)
 def atom(self,k):assert 0<=k<self.n;return N(self,k+1)
 def intern(self,op,s=1):
    if op not in self.defs:self.defs[op]=len(self.code);self.code.append(op)
    return N(self,self.defs[op]*s)
 def add(self,a,b):
    u,v=a.x,b.x
    if not u:return b
    if not v:return a
    if u==-v:return self.zero
    if u==v:return self.scale(a,2)
    s=1 if (u+v)>0 else -1
    return self.intern(('A',*sorted((s*u,s*v))),s)
 def scale(self,a,s):
    if not s or not a.x:return self.zero
    if s==1:return a
    if s==-1:return -a
    v=a.x
    if abs(v)>self.n:
       h=self.code[abs(v)]
       if h[0]=='S':return self.scale(N(self,h[1] if v>0 else -h[1]),s*h[2])
    if v<0:v=-v;s=-s
    return self.intern(('S',v,abs(s)),1 if s>0 else -1)
 def live(self,out):
    todo=list(map(abs,out));seen=set(todo);rem=Counter()
    for i in range(len(self.code)-1,self.n,-1):
        if i not in seen:continue
        k,a,b=self.code[i];seen.add(abs(a));rem[k]+=1
        if k=='A':seen.add(abs(b))
    assert set(range(1,1+self.n))<=seen
    return seen,rem
 def evaluate(self,v,out):
    a=[F(0),*v];assert len(a)==self.n+1
    def val(i):return a[i] if i>=0 else -a[-i]
    for k,i,j in self.code[self.n+1:]:a.append(val(i)+(val(j)) if k=='A' else val(i)*j)
    return [val(i) for i in out]
 def transpose(self,v,out,live):
    a=[F(0)]*len(self.code)
    def inc(i,q):
        if i>0:a[i]+=q
        elif i<0:a[-i]-=q
    for i,q in zip(out,v):inc(i,q)
    for i in sorted(live,reverse=True):
        if i<=self.n:break
        k,x,y=self.code[i];q=a[i]
        if k=='A':inc(x,q);inc(y,q)
        else:inc(x,q*y)
    return a[1:self.n+1]

def field(c,m):
 p,q=c
 def f(L):return sum(F(v)*m**i for i,v in L)
 return f(p)/f(q)

def expr(c,m):
 def f(n):
    if isinstance(n,ast.Constant):return F(n.value)
    if isinstance(n,ast.Name):assert n.id=='m';return F(m)
    if isinstance(n,ast.UnaryOp):assert isinstance(n.op,ast.USub);return -f(n.operand)
    assert isinstance(n,ast.BinOp)
    x,y=f(n.left),f(n.right)
    if isinstance(n.op,ast.Add):return x+y
    if isinstance(n.op,ast.Sub):return x-y
    if isinstance(n.op,ast.Mult):return x*y
    if isinstance(n.op,ast.Div):return x/y
    if isinstance(n.op,ast.Pow):assert y.denominator==1;return x**int(y)
    raise TypeError(n)
 return f(ast.parse(c,mode='eval').body)

def fill(leg,C,R,plans,d):
 m=d-6;c=(leg+1)%3;U=list(range(6,d));A={};Z=C.zero
 for i,j in product(R[leg],R[c]):A[i,j]=C.atom(len(A))
 for row in reversed(plans):
    coord=tuple(row['coordinate']);role=row['role']
    if role!=leg:continue
    P=row['plan'];fixed=tuple(map(tuple,P['fixed']))
    def T(q,i):return (q[0],i) if q[1]==6 else q
    def a(u,v):return A.get((u,v),Z)
    @cache
    def value(typ,x,y,i=-1):
        if typ=='ff':return a(x,y)
        if typ=='fo':return sum(a(x,(y,j)) for j in U)
        if typ=='of':return sum(a((x,j),y) for j in U)
        if typ=='diag':return sum(a((x,j),(y,j)) for j in U)
        if typ=='off':return sum(a((x,j),(y,k)) for j in U for k in U if j!=k)
        if typ=='input':return a(T(x,i),T(y,i))
        if typ=='diag_local':return a((x,i),(y,i))
        if typ=='row':return sum(a((x,i),(y,j)) for j in U if i!=j)
        if typ=='col':return sum(a((x,j),(y,i)) for j in U if i!=j)
        raise ValueError(typ)
    def prep(D):
        return [(k[0],tuple(k[1]) if isinstance(k[1],list) else k[1],
                  tuple(k[2]) if len(k)>2 and isinstance(k[2],list) else k[2] if len(k)>2 else None,
                  field((p,q),m)) for k,p,q in D]
    G=[sum(value(k,x,y)*v for k,x,y,v in prep(D)) for D in P['global_rows']]
    L=[prep(D) for D in P['local_rows']]
    vals={j:q for j,q in zip(fixed,G)}
    for a0,D in enumerate(L):
        for i in U:vals[a0,i]=sum((G[-2+a0] if k=='base' else value(k,x,y,i))*v for k,x,y,v in D)
    for j,q in vals.items():
       if row.get('row',role==0):A[coord,j]=q
       else:A[j,coord]=q
 order=[(a,i if i<5 else 5 if i==d-1 else i+1) for a,i in product(range(2),range(d))]
 return [[A.get((u,v),Z) for v in order] for u in order]

def tags(d):
 for tri in combinations(range(d+1),3):
    for i,j,k in permutations(tri):
        for b in (0,3):
            if i<j<k or i>j>k:yield ('triangle_cube',(i,j,k),b)
            yield ('triangle',(i,j,k),b)
 for i,j in combinations(range(d),2):
    for u,v in ((i,j),(j,i)):
       for k in range(6 if (u,v)==(0,1) else 12):yield ('edge',(u,v),k)
 for i in range(d):
    for j in range(26):yield ('boundary',(i,),j)
 for i in range(10):yield ('center',(),i)

def canonical(T,d):
 k,V,r=T
 def sc(V):
    seen={}
    return tuple(i if i<5 else 5 if i==d-1 else -1 if i==d else seen.setdefault(i,6+len(seen)) for i in V)
 a=sc(V)
 # E's display lexicography is X, L, f..., v... on orbit names.
 def key(V):return tuple('X' if i==-1 else 'L' if i==5 else 'f'+str(i) if i<5 else 'v'+str(i-6) for i in V)
 if k=='triangle_cube':a=min((sc(V[i:]+V[:i]) for i in range(3)),key=key)
 return k,a,r

def decode(T,d):
 k,V,r=T
 def v(i):return -1 if i=='X' else 5 if i=='L' else int(i[1]) if i[0]=='f' else 6+int(i[1])
 return k,tuple(map(v,V)),r[0] if isinstance(r,list) else r

def phys(T,d):
 k,V,r=T
 return k,tuple(d if i==-1 else d-1 if i==5 else i if i<5 else i-1 for i in V),r

def gauge(T,d,p):
 if p:return F(1)
 k,V,b=T;t=d-2
 if k=='triangle' or k=='triangle_cube':return F((1 if b==0 else -1)*(-t if d in V else 1))
 if k=='edge':return F(1)
 if k=='boundary':
    if b>=24:return F(t*(t+1)*(1 if b==24 else -1))
    return F((-t,-t,-t,-t,-t,t,2*t,2*t)[b//3])
 if b<6:return F(-t)
 return F(-(-1,-1,1,1)[b-6]*(-1,1,-1,1)[b-6]*t**3,8)

class Source:
 def __init__(self,M):
    self.d=d=len(M)//2;self.X=d;self.t=F(d-2)
    self.Y,self.g,self.shiftY=fused(M,with_g='factory')
    self.p=None;self.frontier=set();self.steiner=False;self.bulk=False
 def ord(self,i):return 5<=i<self.d-1
 def install(self,p,P,C,R,bulk_both=False):
    self.p=p;self.P=P;self.coef=C;self.cover=R;self.bulk=p==0 or bulk_both;self.coef_normalized=bulk_both
    if self.bulk:self.shiftY(P/3)
    self.gT=self.g+(F(7,6) if self.bulk else F(-1,2))*P
    self.gPi=self.g+P/3 if self.bulk else self.g
    self.hrestore=(self.d-7)*(P/3) if self.bulk else None
 def cell(self,i,j):return self.Y(i,j,self.bulk and i!=j and self.ord(i) and self.ord(j))
 def y(self,k,i,j):
    x=self.cell(i,j)[0][k]
    if isinstance(x,N):self.frontier.add(abs(x.x))
    return x
 @cache
 def row(self,k,i):
    r=sum(self.y(k,i,j) for j in range(self.d))-self.t*self.y(k,i,self.X)
    return r-self.hrestore if self.bulk and self.ord(i) and k in (0,3) else r
 @cache
 def col(self,k,i):
    r=sum(self.y(k,j,i) for j in range(self.d))-self.t*self.y(k,self.X,i)
    return r-self.hrestore if self.bulk and self.ord(i) and k in (0,3) else r
 @cache
 def H(self,k,i,j):return (self.row(k,j)+self.col(k,i))/2
 @cache
 def ui(self,i):return self.y(1,i,i)+self.g
 @cache
 def edge_args(self,i,j):
    a,b,c,d=(self.y(k,i,j) for k in range(4));short=self.cell(i,j)[1]
    if short is not None:return a,b,c,d,*short
    return a,b,c,d,c+d,b+d,a+c,a+b
 @cache
 def Hoffset(self,k,i,shifted):
    g=self.gT if shifted else self.g
    return 2*g-self.col(k,i)
 @cache
 def edge(self,i,j):
    a,b,c,d,cd,bd,ac,ab=self.edge_args(i,j)
    ap,bp,cp,dp,cdp,bdp,acp,abp=self.edge_args(j,i)
    u,v=self.ui(i),self.ui(j);go=self.p in (0,2) and self.ord(i) and self.ord(j)
    gPi=self.gPi if go else self.g;pi=b+cp-gPi
    t3=2*dp+self.Hoffset(3,i,go)-self.row(3,j);t0=2*ap+self.Hoffset(0,i,go)-self.row(0,j)
    return ((-cd,bd,t3), (cd,pi,bdp+ac+u),
            (ac,t0,ab),(-ac,abp+cd+v,pi))
 @cache
 def bou_const(self):
    X=self.X;y=self.y;g=self.g;t=self.t
    a0,c0,d0=(y(b,X,X) for b in (0,2,3));line=2*t/(t+2)*(c0+g)
    return a0,d0,line,line/2,3*g,(t*a0+g)/(t+1),(t*d0+g)/(t+1)
 @cache
 def boundary(self,i):
    X=self.X;y=self.y;g=self.g;t=self.t;k=(t+2)/2
    a0,d0,line,l2,g3,c24,c25=self.bou_const()
    a,b,c,d=(y(j,i,X) for j in range(4));ap,bp,cp,dp=(y(j,X,i) for j in range(4))
    a,b,c=a-d,b+d,c+d;ap,bp,cp,dp=ap+d,bp-d,cp-d,dp+d
    p,r=self.H(0,i,X)+d,self.H(3,i,X)+d;pp,rp=self.H(0,X,i)-d,self.H(3,X,i)-d
    u=self.ui(i);tail=2*(bp+b)+line-g3+u
    tp=((2*(r-b)-line,c,b), (2*(ap+g-p),a+b,a+c), (2*(rp-g),cp+dp,bp+dp),
        (2*(bp-pp)+line,ap+bp,ap+cp),(bp+c-g,b-ap-g,tail+cp-a),
        (cp+b-g,tail+c-dp,bp-g), (k*b-ap+(k-1)*(cp-a0)-g,a-bp-l2+g,ap-c+g),
        (k*bp+(k-1)*(c-d0)-g,cp-g,dp-b-l2+g))
    return tp,ap+a+c24,dp+c25
 @cache
 def center(self):
    X=self.X;t=self.t;y=self.y;g=self.g
    x,yy,zz = y(0,X,X)-g,y(3,X,X)-g,y(2,X,X)+g
    p,r=self.H(0,X,X),self.H(3,X,X);h=(t+1)/(t+2)
    a=t*t*(8*t*t+10*t+1)/(3*(t+1)**2);b=2*t*t/(t+1)
    u=-t*t/(3*(t+1))*(12*g+(4*t*t+5*t+2)*zz)
    w=h*zz;q=((u+a*x+b*p,x,x+w),(-u-a*yy-b*r,yy+w,yy))
    u0=3*g+(2*t*t+t+1)/(3*(t+2))*zz;x0=x-yy;y0=(1+1/h)*(x+yy)+2*zz
    return q,tuple(u0+i*x0+j*y0 for i,j in ((-1,-1),(-1,1),(1,-1),(1,1)))
 @cache
 def edge_shift(self,k,u,v,q):
    x=self.y(k,u,v)+q*self.P;self.frontier.add(abs(x.x));return x
 @cache
 def arc_delta(self,i,j,x,y):
    if not x:return (1 if y>0 else -1)*self.y(abs(y)-1,i,j)
    if not y:return (-1 if x>0 else 1)*self.y(abs(x)-1,i,j)
    d=tuple((int(y==k)-int(y==-k))-(int(x==k)-int(x==-k)) for k in range(1,5));s=next(q for q in d if q)
    d=tuple(q*s for q in d);r=self.edge_args(i,j);u,v=self.cell(i,j)[2]
    options={(1,1,0,0):r[7],(0,1,0,1):r[5],(0,1,-1,0):u,(1,0,1,0):r[6],(1,0,0,-1):v}
    assert d in options,(d,(x,y));return s*options[d]
 @cache
 def tree_eval(self,V):
    Q={};A=tuple(zip(V,V[1:]+V[:1]));z=(0,0,0);Q[z]=self.y(0,*A[0]).C.zero
    for a,b,h,s in TREE:
        Q[b]=s*Q[a]+self.arc_delta(*A[h],s*a[h],b[h])
    return Q
 def form(self,T,p):
    y=self.y;k,V,b=T
    if k=='triangle' or k=='triangle_cube':
        i,j,l=V;a,c=(2,1) if b==0 else (1,2)
        if k=='triangle_cube':J=[(b,i,j,1),(b,j,l,1),(b,l,i,1)]
        elif p==0:J=[(a,j,l,1),(c,l,i,1),(b,i,j,-1)]
        elif p==1:J=[(a,i,j,1),(c,j,l,1),(b,l,i,-1)]
        else:J=[(a,l,i,1),(c,i,j,1),(b,j,l,-1)]
        if self.steiner and all(map(self.ord,V)):
            n=V.index(min(V));Q=V[n:]+V[:n];A=tuple(zip(Q,Q[1:]+Q[:1]));w={(u,v):e*(col+1) for col,u,v,e in J}
            state=tuple(w[i] for i in A);s=1 if state[0]>0 else -1;J0=tuple(s*u for u in state)
            return s*self.tree_eval(Q)[J0]
        rep=-1;cor=0
        if self.p in (0,2) and sum(map(self.ord,V))==2:
            q=self.coef.get(canonical(T,self.d),0)
            bulk=sum((F(e*(1 if col in (0,3) else -1),3) for col,u,v,e in J if self.bulk and self.ord(u) and self.ord(v)),F(0))
            need=-q/(F(1) if self.coef_normalized else gauge(T,self.d,p))-bulk
            if need:
                for ix,(col,u,v,e) in enumerate(J):
                    if self.ord(u)==self.ord(v):continue
                    orient=self.ord(u);fixed=v if orient else u
                    K=(int(orient),canonical(('z',(fixed,),0),self.d)[1][0],col,need/e)
                    if K in self.cover:rep=ix;cor=need/e;break
                assert rep>=0,(T,need,J)
        v=[e*(self.edge_shift(col,u,w,cor) if ix==rep else y(col,u,w)) for ix,(col,u,w,e) in enumerate(J)]
        return v[0]+v[1]+v[2]
    if k=='edge':
        if V==(0,1):b=(0,1,2,6,7,8)[b]
        q,s=divmod(b,3);return self.edge(*V)[q][(s+p)%3]
    if k=='boundary':
        u=self.boundary(*V)
        if b>=24:return u[b-23]
        q,s=divmod(b,3);return u[0][q][(s+p)%3]
    q,u=self.center()
    if b>=6:return u[b-6]
    r,s=divmod(b,3);return q[r][(s+p)%3]

def load_tree():
    e=json.loads((HERE/'E12-STEINER-ONE-ARC.json').read_text())[0];G=defaultdict(set)
    for a,b,v in e['edges']:
        a,b=tuple(a),tuple(b);G[a].add(b);G[b].add(a)
    z=(0,0,0);P={z};todo=deque([z]);order=[]
    while todo:
        a=todo.popleft()
        for b in sorted(G[a]-P):
            P.add(b);todo.append(b)
            d,s=min((sum(s*u!=v for u,v in zip(a,b)),s) for s in (1,-1));assert d==1
            h=next(j for j in range(3) if s*a[j]!=b[j]);order.append((a,b,h,s))
    assert len(order)==len(e['edges']) and all(tuple(t) in P for t in e['targets'])
    return order
TREE=load_tree()

def circuit(d,shift=True,steiner=True,variant="e12",meta=False):
 plan=json.loads((HERE/'E12-FILL-PLANS.json').read_text());m=d-6
 if variant in ('a2-e16','e20'):plan.append(json.loads((HERE/'E12-A2-FILL-PLAN.json').read_text()))
 order=[(a,i if i<5 else 5 if i==d-1 else i+1) for a,i in product(range(2),range(d))]
 drop=[{tuple(q['coordinate']) for q in plan if q.get('axis',0)==p} for p in range(3)]
 R=[[i for i in order if i not in drop[p]] for p in range(3)]
 assert len(R[0])==2*d-5
 D=json.loads((E/'five-cut-death-seed.json').read_text())['stages'];dead={decode(t,d) for A in D for t,_,_ in A}
 fresh=variant in ('e12-c17','a2-e16','e20');merges={}
 if variant in ('a2-e16','e20'):
    A2=json.loads((E/'six-cut-partial-scout-d9.json').read_text())['results'][4]
    dead.update(decode(t,d) for t,_,_ in A2['death_seed'])
    for a in json.loads((E/'partial-a2-merge-certificate-e12.json').read_text())['steps']:
        assert a['factor']==1 and a['valid'] and not a['both_cancel']
        u,v=(tuple((t[0],tuple(t[1]),t[2])) for t in (a['src'],a['dst']))
        q=F(a['ratio']);assert q in (-1,1);merges[u]=v,q;dead.add(v)
 if fresh:dead.update(('boundary',(2,),k) for k in (0,14,15,16,23))
 if variant=='e20':
    from e20_shared_updates import data as E20,Global
    (ft,f0),marks,(dq,dq0)=E20(d)
    dead.add(ft);dead.update(t for t,x in marks)
 states=[]
 for r in json.loads((E/'five-cut-symbolic-relations.json').read_text()):
    if 'merge' in r:
        T,U=map(lambda x:(x[0],tuple(x[1]),x[2]),r['merge']);dead.add(T);states.append((1,T,{U:expr(r['coeff'],m)}))
    else:
        p=r['factor'];T=r['pivot'];T=(T[0],tuple(T[1]),T[2]);Q={(t[0],tuple(t[1]),t[2]):expr(q,m) for t,q in r['relation']}
        R0=json.loads((E/'five-cut-relations-m9.json').read_text())['relations'][r['stage']]
        dead.update(decode(t,d) for t in R0['drop_symbols']);states.append((p,T,Q))
 T=[Tape(len(R[p])*len(R[(p+1)%3])) for p in range(3)]
 S=[Source(fill(p,T[p],R,plan,d)) for p in range(3)]
 for ss in S:ss.steiner=steiner
 P=[S[p].form(phys(q,d),p)*gauge(phys(q,d),d,p) for p,q,_ in states]
 if shift:
    cert=json.loads((HERE/'E12-SHIFTED-TABLE-BUDGET.json').read_text())
    cover={q['side']:{(u,v,b,expr(c,m)) for u,v,b,c in q['cover']} for q in cert['proof']}
    for (p,_,C),q in zip(states,P):
        if p in cover:S[p].install(p,q,C,cover[p])
 W=[];out=[[],[],[]];synthetic=[];labels=[]
 @cache
 def values(tag,p):
    key=canonical(tag,d);s=S[p];n=s.form(tag,p);w=gauge(tag,d,p)
    for ii,(j,q,C) in enumerate(states):
        if p==j and key in C and (not shift or j==1 or sum(map(s.ord,tag[1]))<2):n=n-(C[key]/w)*P[ii]
    return n
 def bd(k):return 'boundary',(2,),k
 def B0(k):return values(bd(k),1)
 if variant=='e20':
    FP=values(phys(ft,d),1);MP={(p,i):values(('boundary',(i,),v[0][2]),1) for p,v in enumerate(marks) for i in range(5,d-1)}
    DP=B0(15)-B0(23)
    G20=Global(d,S[1],f0,[x for _,x in marks],dq0,FP,MP,DP)
 def push(A,B,C,weight,sy=False,tag=None):
    for p,u in enumerate((A,B,C)):
        assert isinstance(u,N) and u.x;out[p].append(u.x)
    W.append(weight);synthetic.append(sy);labels.append(tag)
 for tag in tags(d):
    key=canonical(tag,d)
    if key in dead:continue
    a,c=values(tag,0),values(tag,2)
    ge=sum(map(S[1].ord,tag[1]));inline_one=ge==1 and tag[0] in ('triangle','triangle_cube')
    if variant=='e20' and ge==2:b=G20.two(tag,lambda:values(tag,1))
    elif variant=='e20' and inline_one:b=G20.one(tag,lambda:values(tag,1))
    else:b=values(tag,1)
    if key in merges:
        aux,ratio=merges[key];T0=phys(aux,d)
        u=next((x for x in tag[1] if S[1].ord(x)),None)
        if u is not None:T0=(T0[0],tuple(u if S[1].ord(x) else x for x in T0[1]),T0[2])
        b=b+ratio*values(T0,1)
    if variant=='e20' and ge<2 and not inline_one:b=G20.low(tag,b)
    push(a,b,c,gauge(tag,d,0),tag[0] in ('triangle','triangle_cube') and d in tag[1],tag)
 if fresh:
    def a(k):return gauge(bd(k),d,0)*values(bd(k),0)
    def b(k):return values(bd(k),1)
    def c(k):return values(bd(k),2)
    v=a(15)+a(23)
    def outB(B,k):return G20.low(('C17',(),k),B) if variant=='e20' else B
    push(-a(14)-a(16),outB(b(16)-2*b(14),0),c(14),F(1),False,('C17',(),0))
    if variant!='e20':push(a(15),outB(b(15)-b(23),1),c(15),F(1),False,('C17',(),1))
    push(v,outB(b(23)+b(0),2),c(15),F(1),False,('C17',(),2))
    if variant=='e12-c17':push(v+a(0),b(0),c(0),F(1),False,('C17',(),3))
 r=(8*d**3+36*d**2-83*d-42)//3
 if variant=='e12-c17':r-=1
 if variant in ('a2-e16','e20'):r-=7*d-4
 if variant=='e20':r-=2*(d-6)+2
 assert len(W)==r,(len(W),r)
 pack=([len(a) for a in R],T,out,W,synthetic,S[2].frontier)
 return (*pack,labels) if meta else pack


def weighted_adjoint(c,out,weights,synthetic,frontier,t):
    """Build the transpose explicitly; push common synthetic weight to the Y frontier."""
    T=Tape(len(weights));z=T.zero
    M=[z]*len(c.code);F0=[z]*len(c.code)
    def inc(M,i,q):
        if i>0:M[i]=M[i]+q
        elif i<0:M[-i]=M[-i]-q
    for j,(i,w,b) in enumerate(zip(out,weights,synthetic)):
        if b:
            assert w in (t,-t);inc(F0,i,T.atom(j)*(w/t))
        else:inc(M,i,T.atom(j)*w)
    todo=range(len(c.code)-1,c.n,-1);touched=Counter()
    for i in todo:
        n,sp=M[i],F0[i];k,x,y=c.code[i]
        if sp.x and (i in frontier or k=='S'):
            touched[k]+=1;n=n+t*sp;sp=z
        if k=='A':
            if n.x:inc(M,x,n);inc(M,y,n)
            if sp.x:inc(F0,x,sp);inc(F0,y,sp)
        else:
            assert not sp.x
            if n.x:inc(M,x,y*n)
    ans=[]
    for i in range(1,c.n+1):
        m,sp=M[i],F0[i]
        if sp.x:touched['input']+=1;m=m+t*sp
        ans.append(m.x)
    return T,ans,touched


def verify(d,shift=True,steiner=True,variant="e12"):
 shape,T,out,W,syn,front=circuit(d,shift,steiner,variant);Q=[c.live(o) for c,o in zip(T,out)]
 counts=[dict(A=r['A'],S=r['S']) for _,r in Q]
 counts[-1]['A']+=len(W)-T[-1].n
 sc=sum(w not in (-1,1) for w in W)
 a,b,c=shape;r=len(W);C=sum(sum(q.values()) for q in counts)+sc
 r0=(8*d**3+36*d*d-83*d-42)//3
 upper=7*r0+19*d*d+874*d-706-(d-6)*(d-7)*(d-14) if steiner else 7*r0+19*d*d+874*d-706
 if variant in ('e12-c17','a2-e16','e20'):
    old_entry=(2*d-5)*(2*d)
    upper+=15 + (r-c*a)-(r0-old_entry)
 if variant in ('a2-e16','e20'):
    L=json.loads((HERE/'E12-A2-FILL-PLAN.json').read_text())['total_linear_poly'];m=d-6
    upper+=L[0]*m*m+L[1]*m+L[2]+2*m+6
 if variant=='e20':
    L=json.loads((HERE/'E20-SHARED-UPDATE-BUDGET.json').read_text())['rank_updates_addition_and_scale_poly'];m=d-6
    upper+=L[0]*m*m+L[1]*m+L[2]
 X,xx,stop=weighted_adjoint(T[2],out[2],W,syn,front,F(d-2));_,xc=X.live(xx)
 C2=sum(sum(q.values()) for q in counts[:2])+sum(xc.values());new_upper=upper-4*d*d+16*d-18
 data=dict(d=d,variant=variant,shift=shift,steiner=steiner,shape=shape,products=r,linear=C,phase_counts=counts,product_scales=sc,certified_upper=upper,
     deferred_linear=C2,deferred_output=dict(xc),deferred_stop=dict(stop),deferred_certified_upper=new_upper if shift else None)
 assert C2<=new_upper or not shift
 print(data,flush=True)
 g=random.Random(926574+d);seed=[]
 for j in range(3):
    u=[[F(g.randint(-3,4),g.randint(1,5)) for _ in range(t.n)] for t in T];seed.append(u)
 for vv in seed:
    A,B,G=vv
    med=[x*y*w for x,y,w in zip(T[0].evaluate(A,out[0]),T[1].evaluate(B,out[1]),W)]
    Z=T[2].transpose(med,out[2],Q[2][0])
    Y=X.evaluate([z/w for z,w in zip(med,W)],xx);assert Y==Z
    zz=[sum(A[i*b+j]*B[j*c+k] for j in range(b)) for k in range(c) for i in range(a)]
    assert Z==zz,[(i,x,y) for i,(x,y) in enumerate(zip(Z,zz)) if x!=y][:3]
    DT=T[2].evaluate(G,out[2]);assert sum(x*y for x,y in zip(DT,med))==sum(x*y for x,y in zip(G,zz))
 data['exact_dense_checks']=3*a*c
 archive_variant='a2-final2' if variant=='e20' else variant
 dfile=E/('x'.join(map(str,shape))+f'_m{r}_Q_orbit_native_{archive_variant}.txt.gz')
 if dfile.exists():
    vv=seed[0];vals=[t.evaluate(v,o) for t,v,o in zip(T,vv,out)];n0=0
    with gzip.open(dfile,'rt') as ff:
        assert ff.readline().split()==['FMMQ1',*map(str,shape),str(r)]
        for n,L in enumerate(ff):
            L=list(map(int,L.split()));dd=2;prod0=F(L[0],L[1]);prod1=W[n]
            for p in range(3):
                q=sum(vv[p][L[i]]*L[i+1] for i in range(dd+1,dd+2*L[dd]+1,2));dd+=2*L[dd]+1;prod0*=q;prod1*=vals[p][n]
            assert dd==len(L) and prod0==prod1,(n,prod0,prod1)
            n0+=1
    assert n0==r;data['paired_product_replay']=n0
 Path(f'E12-CONCRETE-CIRCUIT-d{d}'+('' if shift else '-unshifted')+('' if steiner else '-two-add')+('' if variant=='e12' else '-'+variant)+'.json').write_text(json.dumps(data,indent=2)+'\n');print(data,flush=True)
if __name__=='__main__':verify(int(sys.argv[1]) if len(sys.argv)>1 else 13,'--unshifted' not in sys.argv,'--two-add' not in sys.argv,next((x.split('=',1)[1] for x in sys.argv if x.startswith('--variant=')),'e12'))
