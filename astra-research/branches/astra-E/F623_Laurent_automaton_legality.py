#!/usr/bin/env python3
"""Exact Laurent-series correctness of finite-state adaptive tensor recipes."""
from fractions import Fraction as Q
from functools import lru_cache
from collections import deque,Counter
from itertools import product
from pathlib import Path
import contextlib,io,json
P=Path(__file__).parent

def trim(a):
    while a and not a[-1]:a.pop()
    return tuple(a)
def add(a,b):
    v=[0]*max(len(a),len(b))
    for k,c in enumerate(a):v[k]+=c
    for k,c in enumerate(b):v[k]+=c
    return trim(v)
def sc(a,t):return trim([x*t for x in a])
def mul(a,b):
    if not a or not b:return ()
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:v[i+j]+=x*y
    return trim(v)
def divrem(a,b):
    assert b
    u=[Q(0)]*max(0,(len(a)-len(b)+1));v=list(a)
    k=len(b)-1;w=1/Q(b[-1])
    while len(v)>k:
        d=len(v)-1-k;c=Q(v[-1])*w;u[d]=c
        for j,t in enumerate(b):v[j+d]-=c*t
        while v and not v[-1]:v.pop()
    return trim(u),tuple(v)
@lru_cache(maxsize=100000)
def normalize(p,q):
    if not p:return (), (1,)
    assert q
    a,b=p,q
    while b:a,b=b,divrem(a,b)[1]
    if len(a)>1:
        p,r=divrem(p,a);assert not r
        q,r=divrem(q,a);assert not r
    return sc(p,1/Q(q[-1])),sc(q,1/Q(q[-1]))
class Rat:
    __slots__=('p','q')
    def __init__(self,p=(),q=(1,)):
        self.p,self.q=normalize(tuple(p),tuple(q))
    def __bool__(self):return bool(self.p)
    def __add__(self,v):
        if not v:return self
        if not self:return v
        if self.q==v.q:return Rat(add(self.p,v.p),self.q)
        return Rat(add(mul(self.p,v.q),mul(v.p,self.q)),mul(self.q,v.q))
    def __neg__(self):return Rat(sc(self.p,-1),self.q)
    def __sub__(self,v):return self+-v if v else self
    def __mul__(self,v):
        if not self or not v:return Z
        return Rat(mul(self.p,v.p),mul(self.q,v.q))
    def __truediv__(self,v):
        assert v
        if not self:return Z
        return Rat(mul(self.p,v.q),mul(self.q,v.p))
    def __eq__(self,v):return self.p==v.p and self.q==v.q
    def __hash__(self):return hash((self.p,self.q))
    def val(self):
        if not self:return 10**9
        return next(i for i,c in enumerate(self.p) if c)-next(i for i,c in enumerate(self.q) if c)
    def out(self):return [list(map(str,self.p)),list(map(str,self.q))]
Z=Rat();I=Rat((1,));X=Rat((0,1))
def la(c):
    if not c:return Z
    h=-min(0,min(c))
    a=[Q(0)]*(max(c)+h+1)
    for j,w in c.items():a[j+h]=Q(w)
    return Rat(a,(0,)*h+(1,))
def col(A,x,d):
    y=[Z]*d
    for i,j,w in A:
        if x[j]:y[i]=y[i]+w*x[j]
    return y
def row(x,A,d):
    y=[Z]*d
    for i,j,w in A:
        if x[i]:y[j]=y[j]+x[i]*w
    return y
def dot(x,y):
    p=Z
    for q,r in zip(x,y):
        if q and r:p=p+q*r
    return p
def minus(x,y,c):
    return [a-c*b if b else a for a,b in zip(x,y)]
def indep(x,B):
    for k,y in sorted(B.items()):
        if x[k]:x=minus(x,y,x[k]/y[k])
    if not any(x):return None
    k=next(i for i,y in enumerate(x) if y)
    return k,x
def inverse_obs(Zs,ids):
    n=len(Zs)
    A=[[z[i] for z in Zs]+[I if j==k else Z for k in range(n)] for j,i in enumerate(ids)]
    for j in range(n):
        k=next(k for k in range(j,n) if A[k][j])
        A[k],A[j]=A[j],A[k];q=A[j][j]
        A[j]=[x/q if x else Z for x in A[j]]
        for k in range(n):
            if k!=j and A[k][j]:A[k]=minus(A[k],A[j],A[k][j])
    return [a[n:] for a in A]
def test(As,u,v):
    """As list of (word-letter, sparse transition matrix); row u and column v."""
    d=len(u)
    # Exact deduplication of full transitions (keep one actual letter).
    keys={}
    for v0,letter_matrix in As:keys.setdefault(tuple(letter_matrix),v0)
    As=[(lit,A) for A,lit in keys.items()]
    B={};V=[];word=[]
    def column_add(x,w):
        o=indep(x,B)
        if o is not None:
            k,e=o;B[k]=e;V.append(x);word.append(w)
    column_add(v,())
    i=0
    while i<len(V):
        for a,A in As:column_add(col(A,V[i],d),(a,)+word[i])
        i+=1
    R=len(V)
    # Observable representation and sparse transitions in the selected genuine columns.
    ids=sorted(B);Jinv=inverse_obs(V,ids)
    def mkstep(A):
        out=[]
        for j,x in enumerate(V):
            X=col(A,x,d);Y=[X[i] for i in ids];c=[dot(j,Y) for j in Jinv]
            out.extend((i,j,r) for i,r in enumerate(c) if r)
        return out
    M=[(a,mkstep(A)) for a,A in As]
    start=[dot(u,x) for x in V]
    # Triangular basis over the valuation ring QQ[t]_(t), not over QQ(t).
    L={};queue=deque()
    def plus(x, ancestry):
        anychange=False
        for j,p in enumerate(x):
            if p.val()<1:return ['bad',j,p,ancestry]
        for j in range(R):
            if not x[j]:continue
            if j not in L:
                L[j]=(x,ancestry);queue.append((x,ancestry));return ['change',j,x,ancestry]
            y,aw=L[j]
            if x[j].val()<y[j].val():
                L[j]=(x,ancestry);queue.append((x,ancestry))
                x,y=y,x;ancestry,aw=aw,ancestry;anychange=True
            b=x[j]/y[j];assert b.val()>=0
            x=minus(x,y,b)
            ancestry=ancestry|aw
        return ['stable' if not anychange else 'change',-1,None,None]
    def explain(x):
        _,j,p,W=x
        suff=word[j];r0=V[j]
        T=dict(As)
        for w in W:
            y=u
            for a in w:y=row(y,T[a],d)
            uv=dot(y,r0)
            if uv.val()<1:
                return dict(legal=False,observable_dimension=R,distinct_letters=len(M),witness=list(w+suff),valuation=uv.val(),coefficient=uv.out())
        raise AssertionError('linear combination cannot introduce invalid valuation')
    a=plus(start,{()})
    if a[0]=='bad':return explain(a)
    steps=0
    while queue:
        x,W=queue.popleft()
        for a,A in M:
            steps+=1;o=plus(row(x,A,R),{w+(a,) for w in W})
            if o[0]=='bad':return explain(o)
    # Lattice closes only if all actual transitions reduce to zero.
    for x,_ in L.values():
        for _,A in M:
            z=row(x,A,R)
            for k,(y,_) in sorted(L.items()):
                if z[k]:
                    assert z[k].val()>=y[k].val()
                    z=minus(z,y,z[k]/y[k])
            assert not any(z)
    return dict(legal=True,observable_dimension=R,closed_lattice_dimension=len(L),distinct_letters=len(M),
                lattice_pivot_valuations={k:x[k].val() for k,(x,_) in L.items()},transitions_checked=steps)
def rescale(v,p=2):
    return {k:x*Q(p)**k for k,x in v.items()}
def demo():
    # A two-state exact legal series with internal negative matrix exponents
    # (gauge conjugation), versus a coefficient obstruction in the same graph.
    Xin=Rat((1,),(0,1))
    u=[I,Z];v=[Z,I]
    a=[('a',[(0,1,Xin)]),('b',[(1,0,X*X)])]
    # Change initial gauge so the only accepted nonempty words carry val >=1.
    good=test(a,[X*X,Z],v);bad=test(a,u,v)
    assert good['legal'] and not bad['legal'] and bad['witness']==['a']
    out=dict(legal_with_negative_edges=good,illegal_with_same_edges=bad)
    # Full dense and natural masks share the same continuation alphabet.
    with contextlib.redirect_stdout(io.StringIO()):
        from F622_smirnov_masked_border_through_fixed_packets import T,coefs,canonical
    S=coefs(T,3);T0=coefs(T[:1],3);U=canonical(3)
    Sd={x:{k:z[x] for k,z in S.items() if x in z} for x in product(range(9),repeat=3)}
    Td={x:{k:z[x] for k,z in T0.items() if x in z} for x in product(range(9),repeat=3)}
    def test_smirnov(partial):
       # Candidate mode 0 first digit, 1 thereafter, 2 scaled second digit then mode 1,
       # and mode 3 subtracts the target. Each is paired with original mask q.
       Qs=(0,1,2,4,3,5,6,7)
       d=32;u=[Z]*d;u[0]=I;u[24]=-I;v=[I]*d
       M=[]
       for x in Sd:
          h=sum((a==3)<<(2-g) for g,a in enumerate(x))
          c=la(Sd[x]);dd=la(rescale(Sd[x]));b=la(Td[x]);E=[]
          def w(i,j,q,h,t):
              if t:E.append((8*i+q,8*j+h,t))
          for q in Qs:
              if not q&h:
                  if partial:
                      w(0,1,q,h,c-b);w(0,2,q,h,b)
                  else:
                      w(0,2,q,h,c)
                  w(1,1,q,h,c);w(2,1,q,h,dd)
                  if x in U:w(3,3,q,h,I)
          M.append((x,E))
       return test(M,u,v)
    print('small Laurent loop checks',out,flush=True)
    out['Smirnov_uniform_rescale_at_level_two']=test_smirnov(False)
    print('first physical test passed',out['Smirnov_uniform_rescale_at_level_two'],flush=True)
    out['Smirnov_rescale_only_first_outer_product']=test_smirnov(True)
    assert out['Smirnov_uniform_rescale_at_level_two']['legal'] and not out['Smirnov_rescale_only_first_outer_product']['legal']
    (P/'F623_LAURENT_AUTOMATON_LEGALITY_EXACT.json').write_text(json.dumps(out,indent=1)+'\n')
    print(json.dumps(out,indent=1))
if __name__=='__main__':demo()
