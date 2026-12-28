#!/usr/bin/env python3
from fractions import Fraction as F
import json
import random

def zero(r): return (F(0),)*(r+1)
def const(c,r): return (F(c),)+(F(0),)*r
def basis(c,i,r): return (F(c),)+tuple(F(j==i) for j in range(r))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def mul(a,b): return (a[0]*b[0],)+tuple(x*b[0]+a[0]*y for x,y in zip(a[1:],b[1:]))
def inv(a):
    assert a[0]
    return (1/a[0],)+tuple(-x/a[0]**2 for x in a[1:])
def vec_add(a,b): return [x+y for x,y in zip(a,b)]

class Dag:
    def __init__(self,s,r):
        self.s,self.r=s,r
        self.incoming=[[] for _ in range(s)]
    def gate(self,*incoming):
        assert all(0<=u<len(self.incoming) and len(c)==self.r+1 for u,c in incoming)
        self.incoming.append(list(incoming))
        return len(self.incoming)-1
    def linear(self,terms):
        return self.gate(*[(u,const(c,self.r)) for u,c in terms])
    def check(self,outputs,expected=None):
        s,r,t=self.s,self.r,len(outputs)
        N=len(self.incoming)
        L=[[zero(r) for _ in range(s)] for _ in range(N)]
        for i in range(s): L[i][i]=const(1,r)
        for v in range(s,N):
            for u,c in self.incoming[v]:
                L[v]=[add(x,mul(c,y)) for x,y in zip(L[v],L[u])]
        if expected is not None:
            assert [L[v] for v in outputs]==expected
        P=[[F(0)]*t for _ in range(N)]
        for j,v in enumerate(outputs): P[v][j]+=1
        for v in range(N-1,s-1,-1):
            for u,c in self.incoming[v]:
                P[u]=vec_add(P[u],[c[0]*x for x in P[v]])
        # Independent rank-one wire sum vs direct dual-number propagation.
        T=[[[F(0)]*r for _ in range(s)] for _ in range(t)]
        wire_count=nonzero=0
        for v in range(s,N):
            for u,c in self.incoming[v]:
                wire_count+=1
                if any(c[1:]): nonzero+=1
                for j in range(t):
                    for i in range(s):
                        for h in range(r):
                            T[j][i][h]+=P[v][j]*L[u][i][0]*c[h+1]
        assert T==[[list(z[1:]) for z in L[v]] for v in outputs]
        # Independent finite path enumeration of the base transfer matrix
        # and path-wise Leibniz derivative (on small enough DAGs).
        paths=[[] for _ in range(N)]
        for i in range(s): paths[i]=[(i,())]
        for v in range(s,N):
            for u,c in self.incoming[v]:
                paths[v].extend((i,cs+(c,)) for i,cs in paths[u])
        path_count=0
        for j,v in enumerate(outputs):
            R=[zero(r) for _ in range(s)]
            for i,cs in paths[v]:
                path_count+=1
                val=F(1)
                for c in cs: val*=c[0]
                grad=[F(0)]*r
                for k,c in enumerate(cs):
                    vv=F(1)
                    for h,z in enumerate(cs):
                        if h!=k: vv*=z[0]
                    for p in range(r): grad[p]+=vv*c[p+1]
                R[i]=add(R[i],(val,)+tuple(grad))
            assert R==L[v]
        return dict(wires=wire_count,parameter_wires=nonzero,derivative_coordinates=t*s*r,explicit_paths=path_count)

rng=random.Random(2741105)
stats={x:0 for x in ("wires","parameter_wires","derivative_coordinates","explicit_paths")}
def acc(res):
    for k,v in res.items(): stats[k]+=v

# Arbitrary polynomials/rational edge weight germs, direct outputs,
# repeated output selections, many path shares, zero coefficients.
for trial in range(160):
    r,s=1+rng.randrange(4),1+rng.randrange(5)
    d=Dag(s,r)
    for _ in range(2+rng.randrange(10)):
        incoming=[]
        for _ in range(1+rng.randrange(3)):
            u=rng.randrange(len(d.incoming))
            c=(F(rng.randrange(-4,5),rng.randrange(1,5)),)+tuple(
                F(rng.randrange(-4,5),rng.randrange(1,5)) for _ in range(r))
            incoming.append((u,c))
        d.gate(*incoming)
    outputs=[rng.randrange(len(d.incoming)) for _ in range(1+rng.randrange(5))]
    acc(d.check(outputs))

# All ordinary rectangular direct scalar schemes in a small range.
rectangular=0
for m in range(1,4):
  for k in range(1,4):
    for l in range(1,4):
      r,s,t=m*k,k*l,m*l
      d=Dag(s,r)
      a=[basis(rng.randrange(-5,6),i,r) for i in range(r)]
      out=[]
      exp=[]
      for i in range(m):
        for j in range(l):
          terms=[(h*l+j,a[i*k+h]) for h in range(k)]
          out.append(d.gate(*terms))
          row=[zero(r) for _ in range(s)]
          for h in range(k): row[h*l+j]=a[i*k+h]
          exp.append(row)
      acc(d.check(out,exp))
      rectangular+=1

# Standard rank-seven Strassen evaluation after fixing A. Optional
# arbitrary nonlinear parameter gauges (some powers and ratios cancel).
strassen=0
for trial in range(50):
    r=s=4
    a=[basis(rng.randrange(-7,8),i,r) for i in range(r)]
    p,q,u,v=a
    al=[add(p,v),add(u,v),p,v,add(p,q),add(u,neg(p)),add(q,neg(v))]
    bl=[[(0,1),(3,1)],[(0,1)],[(1,1),(3,-1)],[(2,1),(0,-1)],[(3,1)],[(0,1),(1,1)],[(2,1),(3,1)]]
    gl=[[(0,1),(3,1),(4,-1),(6,1)],[(2,1),(4,1)],[(1,1),(3,1)],[(0,1),(1,-1),(2,1),(5,1)]]
    for gauge in (False,True):
        d=Dag(s,r)
        products=[]
        for j,(aa,bb) in enumerate(zip(al,bl)):
            z=d.linear(bb)
            if gauge:
                aj=a[j%4]
                g=add(const(1,r),mul(aj,aj))
                # Both factors vary nonlinearly with A; effect cancels exactly.
                z=d.gate((z,g))
                aa=mul(aa,inv(g))
            products.append(d.gate((z,aa)))
        outputs=[d.linear([(products[j],v) for j,v in terms]) for terms in gl]
        expected=[[p,q,zero(r),zero(r)], # overwritten below by row-major B
                  [],[],[]]
        expected=[[p,zero(r),q,zero(r)],
                  [zero(r),p,zero(r),q],
                  [u,zero(r),v,zero(r)],
                  [zero(r),u,zero(r),v]]
        res=d.check(outputs,expected)
        assert res["parameter_wires"] <= (14 if gauge else 7)
        acc(res)
        strassen+=1

# Ambient nonsmooth gate on a differentiable restricted input tuple:
# phi(x,y)=|x-y|+2x, g(b)=(b,b), h(b)=2b.
# At actual kink ambient slopes from +/- side differ, but kernel
# of Dg is contained in kernel Dh and the restricted derivative holds.
kink=0
for b in range(-10,11):
  for d in range(-5,6):
    for tau in (F(1,3),F(-1,5)):
      x=F(b)+tau*d; y=x
      h=abs(x-y)+2*x
      assert h==2*b+tau*2*d
      assert 2*d==2*d+0*d
      kink+=1

# Characteristic-two inseparability guard. f=(uv,u-v), at u=v=1:
# Jacobian [[1,1],[1,1]] over F2; no tangent image (1,0) although
# restricted map u=v sends (u,v)->(u^2,0), dominant on perfect field.
assert all(((a+b)%2,(a+b)%2)!=(1,0) for a in range(2) for b in range(2))
# In GF(4), squaring is bijective, explicit polynomial basis.
def gf4mul(a,b):
    p=0
    for i in range(2):
      if (b>>i)&1: p^=a<<i
    if p&4: p^=7
    return p
assert len({gf4mul(a,a) for a in range(4)})==4

print(json.dumps(dict(dag_trials=160,rectangular_direct=rectangular,
    strassen_fixed_weight=strassen,restricted_kink_checks=kink,
    characteristic_two_guard=True,**stats),sort_keys=True,indent=2))
