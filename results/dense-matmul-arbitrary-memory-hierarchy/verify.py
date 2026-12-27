#!/usr/bin/env python3
"""Exact nested support transformations and literal distributed hierarchy schedules."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import ceil, prod
import random,json
rng=random.Random(479302);c=Counter()

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def mul(a,k):return tuple(x*k for x in a)
def sm(p):return tuple(sum(a) for a in zip(*p)) if p else (F(0),)*3
def v(x):return tuple(sum(x)-a for a in x)
def tri(p):return 2*max(p)<=sum(p)
def inv(p):assert tri(p);return tuple(F(sum(p)-2*i,2) for i in p)
def w(x):
 a,b,z=sorted(map(F,x),reverse=True)
 return a+b if z*(a+b)<=a*b else (a*b+a*z+b*z)**2/(4*a*b*z)
def body(p):return w(inv(p)) if tri(p) else max(p)
def check(p,r,cap):
 assert len(p)==len(r)==len(cap)
 for i,q in enumerate(p):
    assert min(q)>=0 and body(q)<=r[i]
    if cap[i] is not None:assert max(sm(p[:i+1]))<=cap[i]
def rand_vec(b):
 p=tuple(F(rng.randrange(31),rng.randrange(1,11)) for _ in range(3));z=body(p)
 return mul(p,min(1,b/z)) if z else p

def repair(a,b):
 # Repair a failing triangle using b, preserve b's triangle if it already had one.
 i=max(range(3),key=lambda j:a[j]);j,k=[x for x in range(3) if x!=i]
 d=a[i]-a[j]-a[k];assert d>0 and tri(add(a,b))
 L=b[j]+b[k]-d;lo=max(0,L-b[k]);hi=min(L,b[j])
 if tri(b):lo=max(lo,F(L-b[i],2));hi=min(hi,F(L+b[i],2))
 assert lo<=hi
 bj=lo;bk=L-lo;aa=list(a);bb=list(b);aa[j]+=b[j]-bj;aa[k]+=b[k]-bk;bb[j]=bj;bb[k]=bk
 assert tri(aa) and add(aa,bb)==add(a,b) and max(aa)==a[i]
 if tri(b):assert tri(bb)
 return tuple(aa),tuple(bb),i

def repair_nested(p,q,r,cap,rq):
 p=list(p);a=sm(p);assert tri(add(a,q));check(p,r,cap);assert body(q)<=rq
 if not tri(a):
    a1,q1,i=repair(a,q);p=[mul(a1,t[i]/a[i]) for t in p]
    assert sm(p)==a1;check(p,r,cap);assert body(q1)<=rq; q=q1;a=a1;c['failed_prefix_degenerate_repair']+=1
 if not tri(q):
    q1,a1,_=repair(q,a)
    p=[tuple(x*a1[i]/a[i] if a[i] else F(0) for i,x in enumerate(t)) for t in p]
    assert sm(p)==a1 and tri(a1);check(p,r,cap);assert body(q1)<=rq;q=q1;a=a1;c['decrease_prefix_preserving_caps']+=1
 assert tri(a) and tri(q)
 if len(p)==1:return p,q
 pref,last=repair_nested(p[:-1],p[-1],r[:-1],cap[:-1],r[-1]);p=pref+[last];assert sm(p)==a;check(p,r,cap);return p,q

def transformations():
 for _ in range(2500):
    k=rng.randrange(1,7);r=[F(rng.randrange(0,20),4) for _ in range(k)];p=[rand_vec(x) for x in r];cap=[max(sm(p[:i+1]))+F(rng.randrange(7),8) for i in range(k)]
    check(p,r,cap);old=sm(p);j=rng.randrange(k)
    if j<k-1:
        t=r[j]*F(rng.randrange(9),8);m=mul(p[j],t/r[j]) if r[j] else (F(0),)*3;p[j]=sub(p[j],m);p[j+1]=add(p[j+1],m);r[j]-=t;r[j+1]+=t
        check(p,r,cap);assert sm(p)==old;c['monotone_count_budget_moves']+=1
    d=F(rng.randrange(1,9),4);newr=r.copy();newr[-1]+=d
    # Joint-shift inclusion: split off the extra share of the final budget.
    pnew=[rand_vec(x) for x in newr];cap2=[max(sm(pnew[:i+1])) for i in range(k)];t=mul(pnew[-1],d/newr[-1]);pold=pnew[:-1]+[sub(pnew[-1],t)]
    check(pold,r,cap2);assert body(t)<=d and add(sm(pold),t)==sm(pnew);c['joint_shift_support_guards']+=1
 for _ in range(10000):
    k=rng.randrange(1,7);p=[tuple(F(rng.randrange(0,17),rng.randrange(1,5)) for _ in range(3)) for _ in range(k)];q=tuple(F(rng.randrange(0,17),rng.randrange(1,5)) for _ in range(3));a=add(sm(p),q)
    if not tri(a):continue
    r=[body(t)+F(rng.randrange(4),4) for t in p];rq=body(q);cap=[max(sm(p[:i+1]))+F(rng.randrange(4),4) for i in range(k)]
    pp,qq=repair_nested(p,q,r,cap,rq);assert all(tri(t) for t in pp+[qq]);assert add(sm(pp),qq)==a
    assert add(sm([inv(t) for t in pp]),inv(qq))==inv(a);c['actual_nested_triangle_repairs']+=1
 # Actual simultaneous bin count constraints and shift transformations.
 for _ in range(1500):
    k=rng.randrange(1,7);base=sorted([F(rng.randrange(1,30),4) for _ in range(k)],reverse=True)
    z0=base[0];y0=base[1:];delta=F(rng.randrange(1,9),4)
    target=[t+delta for t in base];a=[]
    for i,t in enumerate(target):a.append(F(rng.randrange(0,int(4*min(t,a[-1] if a else t))+1),4))
    z=a[0];y=a[1:];bud=[a[i]-a[i+1] if i<k-1 else a[i] for i in range(k)];p=[rand_vec(x) for x in bud];caps=[max(sm(p[:i+1]))+F(rng.randrange(3),4) for i in range(k)]
    # Increase z then each y in order, preserving same total and cumulative caps.
    bud[0]+=target[0]-a[0]
    for i in range(1,k):
        inc=target[i]-a[i];assert inc>=0 and inc<=bud[i-1]
        if inc:
            t=mul(p[i-1],inc/bud[i-1]);p[i-1]=sub(p[i-1],t);p[i]=add(p[i],t);bud[i-1]-=inc;bud[i]+=inc
        check(p,bud,caps)
    assert bud==[target[i]-target[i+1] if i<k-1 else target[i] for i in range(k)]
    t=mul(p[-1],delta/bud[-1]);p[-1]=sub(p[-1],t);bud[-1]-=delta;check(p,bud,caps);assert body(t)<=delta;c['nested_multidimensional_bin_guards']+=1

def physical_relocation():
 for _ in range(3500):
    L=rng.randrange(1,8);mu=sorted(F(rng.randrange(0,25),4) for _ in range(L));gamma=[F(rng.randrange(0,33),4) for _ in range(L)];d=[max(0,g-m) for g,m in zip(gamma,mu)];act=[]
    for i,z in enumerate(d):
        if not act or z<=d[act[-1]]:act.append(i)
    for i in range(L):
        if i not in act:
            j=max(t for t in act if t<i);assert mu[i]>=mu[j] and gamma[i]>gamma[j];c['dominated_interface_guards']+=1
    B=rand_vec(F(rng.randrange(17),4));B=inv(B) if tri(B) else mul((F(1),F(1),F(1)),max(B)/2)
    # Build shape parts within the active rank-count budget differences.
    Y=[]
    for i in range(len(act)-1):
        a=tuple(F(rng.randrange(0,9),4) for _ in range(3));bud=d[act[i]]-d[act[i+1]];z=w(a);Y.append(mul(a,min(1,bud/z)) if z else a)
    H=tuple(F(rng.randrange(0,9),4) for _ in range(3));z=w(H);H=mul(H,min(1,d[act[-1]]/z)) if z else H
    # Scale all local active pieces to enforce actual cumulative memory and raw cap.
    acc=B;fac=F(1)
    for i,j in enumerate(act):
        val=max(v(acc));lam=min(mu[j],gamma[j]);fac=min(fac,lam/val) if val else fac
        if i<len(Y):acc=add(acc,Y[i])
    B=mul(B,fac);Y=[mul(a,fac) for a in Y]
    X=[(F(0),)*3 for _ in range(L)]
    for i,y in enumerate(Y):X[act[i+1]-1]=y
    X[L-1]=H
    # Exact resource inequalities for physical relocation, no inactive-tier overlarge tile.
    for l in range(L):
        T=add(B,sm(X[:l]));b=max(v(T));suffix=sum(w(x) for x in X[l:]);assert b<=mu[l] and b+suffix<=gamma[l];c['actual_relocated_tier_budgets']+=1
    c['physical_budget_profiles']+=1

# Actual memory hierarchy. Modes use coordinates and exact integer values, source owners,
# store tier; every movement follows adjacent physical interfaces and optionally horizontal DMA.
# All field operations explicitly occur at level 0. No free arithmetic in slow memory.
def classical(a,b,c):return ((a,b,c),[({(i,h):1},{(h,j):1},{(i,j):1}) for i,h,j in product(range(a),range(b),range(c))])
def S(*t):return dict(t)
def strassen():
 a,b,c,d=(0,0),(0,1),(1,0),(1,1)
 return ((2,2,2),[(S((a,1),(d,1)),S((a,1),(d,1)),S((a,1),(d,1))), (S((c,1),(d,1)),S((a,1)),S((c,1),(d,-1))), (S((a,1)),S((b,1),(d,-1)),S((b,1),(d,1))), (S((d,1)),S((c,1),(a,-1)),S((a,1),(c,1))), (S((a,1),(b,1)),S((d,1)),S((a,-1),(b,1))), (S((c,1),(a,-1)),S((a,1),(b,1)),S((d,1))), (S((b,1),(d,-1)),S((c,1),(d,1)),S((a,1)))])
class Mem:
 def __init__(self,P,L):
    self.P=P;self.L=L;self.live=[[0]*L for _ in range(P)];self.peak=[[0]*L for _ in range(P)];self.V=[[0]*(L-1) for _ in range(P)];self.H=[0]*P;self.ops=[0]*P;self.count=Counter()
 def bump(self,p,l,k):self.live[p][l]+=k;assert self.live[p][l]>=0;self.peak[p][l]=max(self.peak[p][l],self.live[p][l])
 def transient(self,p,l):self.bump(p,l,1);self.bump(p,l,-1)
 def move(self,p,l,q,k):
    if p!=q:
        for a in range(l,self.L-1):self.V[p][a]+=1;self.transient(p,a+1)
        self.H[p]+=1;self.H[q]+=1;self.count['horizontal_messages']+=1;self.transient(q,self.L-1)
        for a in range(self.L-1,k,-1):self.V[q][a-1]+=1;self.transient(q,a-1)
    elif l!=k:
        for a in range(min(l,k),max(l,k)):self.V[p][a]+=1;self.transient(p,a);self.transient(p,a+1)
 def alloc(self,r,s,G,l,off=0):
    own=[G[(off+i)%len(G)] for i in range(r*s)]
    for p in own:self.bump(p,l,1)
    self.count['literal_allocations']+=r*s
    return (r,s,[0]*(r*s),own,l)
 def free(self,A):
    for p in A[3]:self.bump(p,A[4],-1)
 def get(self,A,i,j,p,l=0):
    r,s,d,o,lev=A
    if i>=r or j>=s:self.count['virtual_zeros']+=1;return 0
    k=i*s+j;self.move(o[k],lev,p,l);return d[k]
 def put(self,A,i,j,p,z,l=0):
    r,s,d,o,lev=A;k=i*s+j;self.move(p,l,o[k],lev);d[k]=z
 def copy(self,A,G,l,off=0):
    r,s=A[:2];B=self.alloc(r,s,G,l,off)
    for i,j in product(range(r),range(s)):
        p=B[3][i*s+j];B[2][i*s+j]=self.get(A,i,j,p,l)
    self.free(A);return B
 def encode(self,A,M,sh,G,l,off):
    r,s=sh;B=self.alloc(r,s,G,l,off)
    for i,j in product(range(r),range(s)):
        p=B[3][i*s+j];self.bump(p,0,3);z=0
        for (u,v),sgn in M.items():z+=sgn*self.get(A,u*r+i,v*s+j,p);self.ops[p]+=2
        self.put(B,i,j,p,z);self.bump(p,0,-3);self.count['streamed_encoder_cells']+=1
    return B
 def accumulate(self,C,T,W):
    R,S=C[:2];r,s=T[:2]
    for (u,v),sgn in W.items():
      for i,j in product(range(r),range(s)):
        I,J=u*r+i,v*s+j
        if I>=R or J>=S:continue
        p=C[3][I*S+J];self.bump(p,0,3);x=self.get(C,I,J,p);y=self.get(T,i,j,p);self.ops[p]+=2;self.put(C,I,J,p,x+sgn*y);self.bump(p,0,-3);self.count['streamed_decoder_cells']+=1
 @staticmethod
 def shapes(A,B,dims):
    a,h=A[:2];h0,b=B[:2];assert h==h0;i,j,k=dims
    return ((ceil(a/i),ceil(h/j)),(ceil(h/j),ceil(b/k)))
 def leaf(self,A,B,p):
    assert A[4]==B[4]==0 and set(A[3]+B[3])=={p};r,h=A[:2];hh,s=B[:2];assert h==hh
    C=self.alloc(r,s,[p],0);self.bump(p,0,3)
    for i,j in product(range(r),range(s)):
        C[2][i*s+j]=sum(A[2][i*h+k]*B[2][k*s+j] for k in range(h));self.ops[p]+=2*h;self.count['classical_fast_products']+=h
    self.bump(p,0,-3);self.free(A);self.free(B);self.count['fast_leaf_products']+=1;return C
 def drec(self,A,B,lev,base,G,local):
    if not lev:
        p=G[0];A=self.copy(A,[p],self.L-1);B=self.copy(B,[p],self.L-1);return self.local(A,B,p,self.L-1,local)
    dims,terms=base;R=len(terms);shA,shB=self.shapes(A,B,dims);r,s=A[0],B[1];L=self.L-1
    parts=[G[j*len(G)//R:(j+1)*len(G)//R] for j in range(R)];assert all(parts)
    children=[(self.encode(A,U,shA,g,L,0),self.encode(B,V,shB,g,L,shA[0]*shA[1]),g,W) for (U,V,W),g in zip(terms,parts)]
    self.free(A);self.free(B);self.count['horizontal_bfs_nodes']+=1
    vals=[(self.drec(a,b,lev-1,base,g,local),W) for a,b,g,W in children];C=self.alloc(r,s,G,L)
    for T,W in vals:self.accumulate(C,T,W);self.free(T)
    return C
 def hrec(self,A,B,lev,base,levD,baseD,G,off,local):
    if not lev:return self.drec(A,B,levD,baseD,G,local)
    dims,terms=base;L=self.L-1;r,s=A[0],B[1];shA,shB=self.shapes(A,B,dims);C=self.alloc(r,s,G,L,off);off+=r*s;self.count['horizontal_dfs_nodes']+=1
    for U,V,W in terms:
       a=self.encode(A,U,shA,G,L,off);b=self.encode(B,V,shB,G,L,off+shA[0]*shA[1]);T=self.hrec(a,b,lev-1,base,levD,baseD,G,off+shA[0]*shA[1]+shB[0]*shB[1],local);self.accumulate(C,T,W);self.free(T)
    self.free(A);self.free(B);return C
 def local(self,A,B,p,l,local):
    assert A[4]==B[4]==l
    if not l:return self.leaf(A,B,p)
    lev,base=local[l-1]
    return self.lrec(A,B,p,l,lev,base,local)
 def lrec(self,A,B,p,l,lev,base,local):
    if not lev:
        A=self.copy(A,[p],l-1);B=self.copy(B,[p],l-1);T=self.local(A,B,p,l-1,local);return self.copy(T,[p],l)
    dims,terms=base;r,s=A[0],B[1];shA,shB=self.shapes(A,B,dims);C=self.alloc(r,s,[p],l);self.count['local_level_dfs_nodes']+=1
    for U,V,W in terms:
        a=self.encode(A,U,shA,[p],l,0);b=self.encode(B,V,shB,[p],l,0);T=self.lrec(a,b,p,l,lev-1,base,local);self.accumulate(C,T,W);self.free(T)
    self.free(A);self.free(B);return C
 def final(self):
    assert not any(sum(x) for x in self.live);assert sum(self.H)==2*self.count['horizontal_messages'];self.count['vertical_link_words']+=sum(sum(x) for x in self.V);self.count['total_fast_field_ops']+=sum(self.ops);c.update(self.count)

def direct(A,B):
 r,h=A[:2];hh,s=B[:2];assert h==hh
 return [sum(A[2][i*h+k]*B[2][k*s+j] for k in range(h)) for i,j in product(range(r),range(s))]

def actual_schedules():
 bases=[strassen(),classical(2,2,3),classical(2,3,2),classical(1,2,2)]
 for L in range(1,6):
  for k in range(9):
    baseH=bases[k%4];baseD=bases[(k+1)%4];levD=k%2;levH=int(k%3==0);P=len(baseD[1])**levD*(1+int(k%4==0));G=list(range(P));a,b,z=[rng.randrange(3,10) for _ in range(3)]
    local=[(int((j+k)%3==0),bases[(j+k)%4]) for j in range(L-1)]
    M=Mem(P,L);A=M.alloc(a,b,G,L-1);B=M.alloc(b,z,G,L-1,a*b);A[2][:]=[rng.randrange(-5,6) for _ in A[2]];B[2][:]=[rng.randrange(-5,6) for _ in B[2]];truth=direct(A,B)
    T=M.hrec(A,B,levH,baseH,levD,baseD,G,a*b+b*z,local);assert T[2]==truth
    M.free(T);M.final();c['literal_hierarchy_outputs']+=a*z;c['literal_hierarchy_schedules']+=1

def stationary_grid_schedules():
 # A grid with at least one unsliced index. The corresponding mode is truly stationary.
 # Initial inputs are unique within each intended recipient group; copies route in slow memory.
 for L in range(2,6):
   for grid in [(1,2,2),(2,1,2),(2,2,1),(1,1,3),(1,3,1),(3,1,1)]:
      gr,gh,gc=grid; r,h,s=(rng.randrange(gr+2,gr+6),rng.randrange(gh+2,gh+6),rng.randrange(gc+2,gc+6))
      P=prod(grid);idx={t:i for i,t in enumerate(product(range(gr),range(gh),range(gc)))};M=Mem(P,L);lev=L-1
      rr=[(i*r//gr,(i+1)*r//gr) for i in range(gr)];hh=[(i*h//gh,(i+1)*h//gh) for i in range(gh)];ss=[(i*s//gc,(i+1)*s//gc) for i in range(gc)]
      GA=[[rng.randrange(-5,6) for _ in range(h)] for _ in range(r)];GB=[[rng.randrange(-5,6) for _ in range(s)] for _ in range(h)];truth=[sum(GA[i][k]*GB[k][j] for k in range(h)) for i,j in product(range(r),range(s))]
      AA={};BB={};T={}
      h0=M.count['horizontal_messages']
      for i,j in product(range(gr),range(gh)):
         a0,a1=rr[i];b0,b1=hh[j];G=[idx[i,j,k] for k in range(gc)];A=M.alloc(a1-a0,b1-b0,G,lev);A[2][:]=[GA[u][v] for u,v in product(range(a0,a1),range(b0,b1))]
         for k,p in enumerate(G):
            X=M.alloc(a1-a0,b1-b0,[p],lev)
            for u,v in product(range(a1-a0),range(b1-b0)):X[2][u*(b1-b0)+v]=M.get(A,u,v,p,lev)
            AA[i,j,k]=X
         M.free(A)
      ha=M.count['horizontal_messages']-h0
      if gc==1:assert ha==0;c['literal_stationary_input_mode_guards']+=1
      h0=M.count['horizontal_messages']
      for j,k in product(range(gh),range(gc)):
         b0,b1=hh[j];c0,c1=ss[k];G=[idx[i,j,k] for i in range(gr)];B=M.alloc(b1-b0,c1-c0,G,lev);B[2][:]=[GB[u][v] for u,v in product(range(b0,b1),range(c0,c1))]
         for i,p in enumerate(G):
            X=M.alloc(b1-b0,c1-c0,[p],lev)
            for u,v in product(range(b1-b0),range(c1-c0)):X[2][u*(c1-c0)+v]=M.get(B,u,v,p,lev)
            BB[i,j,k]=X
         M.free(B)
      hb=M.count['horizontal_messages']-h0
      if gr==1:assert hb==0;c['literal_stationary_input_mode_guards']+=1
      h0=M.count['horizontal_messages'];local=[(1 if (l+L)%3==0 else 0,strassen()) for l in range(L-1)]
      for t,p in idx.items():T[t]=M.local(AA[t],BB[t],p,lev,local)
      assert M.count['horizontal_messages']==h0
      actual=[None]*(r*s);h0=M.count['horizontal_messages']
      for i,k in product(range(gr),range(gc)):
         a0,a1=rr[i];c0,c1=ss[k];G=[idx[i,j,k] for j in range(gh)];C=M.alloc(a1-a0,c1-c0,G,lev)
         for u,v in product(range(a1-a0),range(c1-c0)):
            p=C[3][u*(c1-c0)+v];M.bump(p,0,3);z=sum(M.get(T[i,j,k],u,v,p) for j in range(gh));M.ops[p]+=gh;M.put(C,u,v,p,z);M.bump(p,0,-3);actual[(a0+u)*s+c0+v]=z
         for j in range(gh):M.free(T[i,j,k])
         M.free(C)
      if gh==1:assert M.count['horizontal_messages']==h0;c['literal_stationary_output_mode_guards']+=1
      assert actual==truth;M.final();c['literal_stationary_grid_outputs']+=r*s;c['literal_stationary_grid_schedules']+=1

def exact_optimum_examples():
 for L in range(1,8):
   for _ in range(400):
      a=F(rng.randrange(1,21),8);pi=F(rng.randrange(1,51),8);mu=sorted(F(rng.randrange(0,41),8) for _ in range(L));u=max(F(0),a-4*pi/9);ts=[min(u,m/2) for m in mu]
      assert 9*u/4==max(0,9*a/4-pi)
      for t,m in zip(ts,mu):
          assert 9*(u-t)/4+2*t==max(0,2*a-8*pi/9,9*a/4-pi-m/8)
          c['all_tier_square_exact_optima']+=1
 A=(F(2),F(1),F(1));pi=F(49,24);B0=(F(1,4),)*3;E=sub(A,B0);assert w(E)==F(289,112)
 r=(F(1),F(5),F(5));D0=sum(r)-1/sum(1/i for i in r)
 assert sum(i*j for i,j in zip(v(A),r))==sum(r)+pi*D0
 u=(F(1,2),)*3;assert w(u)==F(9,8) and w(B0)==F(9,16)
 horizontal_endpoint_vertical=w(B0)+max(v(B0));vertical_marginal=F(1,2)+w(E)-pi
 assert horizontal_endpoint_vertical==F(17,16) and vertical_marginal==F(349,336) and horizontal_endpoint_vertical-vertical_marginal==F(1,42)
 D=mul(E,pi/w(E));H=sub(E,D);assert w(D)==pi and w(H)+max(v(B0))==vertical_marginal
 # Exact positive optimizer of E: t_i=xy+xz+yz−2 xyz/a_i, r_i=1/t_i.
 x,y,z=E;P=x*y*z;S=x*y+x*z+y*z;rr=tuple(1/(S-2*P/i) for i in E);D1=sum(rr)-1/sum(1/i for i in rr)
 assert all(i>0 for i in rr) and sum(i*j for i,j in zip(v(E),rr))==w(E)*D1
 c['strict_two_bandwidth_gap']=1

if __name__=='__main__':
 transformations();physical_relocation();actual_schedules();stationary_grid_schedules();exact_optimum_examples();print(json.dumps(dict(c),sort_keys=True,indent=2))
