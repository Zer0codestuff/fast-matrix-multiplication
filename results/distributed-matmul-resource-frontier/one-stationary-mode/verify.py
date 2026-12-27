#!/usr/bin/env python3
"""Literal finite checks for the stationary subspace proof (all integer/rational)."""
from fractions import Fraction as F
from itertools import product, permutations
from collections import Counter, defaultdict
import random, json
rng=random.Random(2361794)
counts=Counter()

class Field:
    def __init__(self,p=0): self.p=p
    def norm(self,x): return x%self.p if self.p else F(x)
    def inv(self,x): return pow(int(x),-1,self.p) if self.p else 1/F(x)
    def rref(self,A):
        if not A:return [],[]
        A=[[self.norm(x) for x in a] for a in A]; m,n=len(A),len(A[0]); k=0;piv=[]
        for j in range(n):
            i=next((i for i in range(k,m) if A[i][j]),None)
            if i is None:continue
            A[k],A[i]=A[i],A[k];q=self.inv(A[k][j]);A[k]=[self.norm(x*q) for x in A[k]]
            for i in range(m):
                if i!=k and A[i][j]:
                    q=A[i][j];A[i]=[self.norm(x-q*y) for x,y in zip(A[i],A[k])]
            piv.append(j);k+=1
            if k==m:break
        return A[:k],piv
    def rank(self,A):return len(self.rref(A)[1])
    def mm(self,A,B):return [[self.norm(sum(x*y for x,y in zip(a,b))) for b in zip(*B)] for a in A]
    def mat(self,m,n):return [[self.norm(rng.randrange(-4,5)) for _ in range(n)] for _ in range(m)]
    def ker(self,A,n):
        R,p=self.rref(A);out=[]
        for j in range(n):
            if j in p:continue
            z=[self.norm(0)]*n;z[j]=self.norm(1)
            for i,k in enumerate(p):z[k]=self.norm(-R[i][j])
            assert all(not self.norm(sum(x*y for x,y in zip(a,z))) for a in A);out.append(z)
        return out

def transpose(A):return list(map(list,zip(*A)))
def flat(A):return [x for a in A for x in a]
def split(A,m,n):return [A[i*n:(i+1)*n] for i in range(m)]
def eye(d):return [[int(i==j) for j in range(d)] for i in range(d)]
def kron_eye(Z,h):
    r,s=len(Z),len(Z[0]);return [[Z[i//h][j//h] if i%h==j%h else 0 for j in range(s*h)] for i in range(r*h)]
def left_inv(U,f):
    # Select independent rows of U, invert the selected square block, zero other columns.
    r=len(U[0]);s=len(U);_,piv=f.rref(transpose(U));assert len(piv)==r
    Q=[U[i]+eye(r)[j] for j,i in enumerate(piv)];T,p=f.rref(Q);assert p==list(range(r))
    W=[[f.norm(0)]*s for j in range(r)]
    for i in range(r):
        for j,k in enumerate(piv):W[i][k]=T[i][r+j]
    assert f.mm(W,U)==eye(r);return W

def color_quotient(E,R,S,h,tag):
    e=len(E);assert e>0
    rows=defaultdict(set)
    for u,v in E:rows[u].add(v)
    buckets=defaultdict(list)
    for u,ns in rows.items():buckets[len(ns).bit_length()-1].append(u)
    b,rs=max(buckets.items(),key=lambda z:sum(len(rows[u]) for u in z[1]));d=1<<b
    L=(e+1).bit_length();v=max(1,d//(4*L));u=len(rs)
    assert u*d*2*(1+S.bit_length())>=e and u*v*16*L*(1+S.bit_length())>=e
    assert u<=R and v<=S and u*v<=e
    # Conservative integer guard v=d/(4 ceil(log2(e+2))); exact union bound on failure.
    if v>=2:
        assert F(v-1,v)**d*u*v<1
        for _ in range(500):
            cs=[rng.randrange(v) for _ in range(S)]
            if all(len({cs[j] for j in rows[i]})==v for i in rs):break
        else:raise AssertionError('unexpected coloring failure in fixed test')
        counts['nontrivial_colorings']+=1
    else:cs=[0]*S
    chosen={(i,c):min(j for j in rows[i] if cs[j]==c) for i in rs for c in range(v)}
    assert len(set((i,j) for (i,c),j in chosen.items()))==u*v
    # Apply the ACTUAL 0/1 local restrictions to every edge and identity label.
    rmap={i:t for t,i in enumerate(rs)};emap={(i,j):(rmap[i],c) for (i,c),j in chosen.items()}
    image=Counter()
    for i,j in E:
       if (i,j) not in emap:continue
       for l in range(h): image[(rmap[i],l,cs[j],l,*emap[(i,j)])]+=1
    target={(i,l,c,l,i,c):1 for i,c,l in product(range(u),range(v),range(h))}
    assert dict(image)==target
    counts['literal_quotient_tensor_entries']+=len(target);counts['edge_color_guards']+=e;counts[tag]+=1
    return u,v

def subspace_cases():
    for p in (0,2,3,101):
      f=Field(p)
      for _ in range(72):
        R0,S0=rng.randrange(1,6),rng.randrange(1,6);h=rng.randrange(1,4);e0=rng.randrange(1,R0*S0+1)
        r,s=R0+rng.randrange(1,3),S0+rng.randrange(1,3)
        # Dense ambient changes, including actual deficient subspaces and mixed bases.
        U,V=f.mat(r,R0),f.mat(s,S0)
        while f.rank(U)!=R0:U=f.mat(r,R0)
        while f.rank(V)!=S0:V=f.mat(s,S0)
        A,_=f.rref(f.mat(e0,R0*S0))
        if not A:continue
        Ws=[f.mm(f.mm(U,split(a,R0,S0)),transpose(V)) for a in A];e=len(Ws)
        assert f.rank([flat(Z) for Z in Ws])==e
        cspan,_=f.rref([a for Z in Ws for a in transpose(Z)]);rspan,_=f.rref([a for Z in Ws for a in Z]);R,S=len(cspan),len(rspan)
        Uc,Vc=transpose(cspan),transpose(rspan);L,K=left_inv(Uc,f),left_inv(Vc,f)
        Zs=[f.mm(f.mm(L,Z),transpose(K)) for Z in Ws]
        for Z,Z0 in zip(Zs,Ws):assert f.mm(f.mm(Uc,Z),transpose(Vc))==Z0;counts['active_reconstructed_cells']+=r*s
        # All actual common Kronecker row/column supports have exactly hR/hS dimensions.
        T=[kron_eye(Z,h) for Z in Ws];assert f.rank([a for Z in T for a in transpose(Z)])==h*R
        assert f.rank([a for Z in T for a in Z])==h*S;counts['actual_kronecker_supports']+=2
        # Pivot order is separable row+column weight, column-major selected order.
        coords=sorted(product(range(R),range(S)),key=lambda ij:ij[0]+R*ij[1]);weights=[i+R*j for i,j in coords]
        B,piv=f.rref([[Z[i][j] for i,j in coords] for Z in Zs]);assert len(piv)==e
        E=set()
        for b,pivot in zip(B,piv):
            i0,j0=coords[pivot];E.add((i0,j0));b0=defaultdict(lambda:f.norm(0))
            for t,coef in enumerate(b):
                if not coef:continue
                i,j=coords[t];ex=weights[t]-weights[pivot];assert ex>=0
                for l in range(h):
                    key=(i,l,j,l,ex);b0[key]=f.norm(b0[key]+coef);counts['literal_Laurent_cells']+=1
            assert {k:v for k,v in b0.items() if k[-1]==0 and v}=={(i0,l,j0,l,0):1 for l in range(h)}
        assert len(E)==e;counts['subspace_pivots']+=e
        color_quotient(E,R,S,h,'small_subspaces')
    # Dense regular-ish neighborhood buckets where independent coloring has >=2 colors.
    for i in range(30):
        R,S=8+i%6,240+i*7;h=1+i%3
        E=set()
        for r in range(R):
            deg=S-rng.randrange(0,20+i%9)
            E.update((r,c) for c in rng.sample(range(S),deg))
        color_quotient(E,R,S,h,'large_degree_masks')

# Literal chronological formal mixed jets with source provenance and fixed local-input reset.
# A jet (constant, X, Y, XY_by_processor). The separately tracked mixed provenance makes
# external-source vanishing checks exact, including redundant divisions and cyclic message paths.
class Jet:
    def __init__(self,c,x,y,ms=None):
        self.c=F(c);self.x=tuple(map(F,x));self.y=tuple(map(F,y));self.ms=ms or ({},{})
    def add(self,b):return Jet(self.c+b.c,[a+c for a,c in zip(self.x,b.x)],[a+c for a,c in zip(self.y,b.y)],[combine(p,q) for p,q in zip(self.ms,b.ms)])
    def scale(self,k):return Jet(self.c*k,[a*k for a in self.x],[a*k for a in self.y],[{ij:x*k for ij,x in p.items() if x*k} for p in self.ms])
    def mul(self,b,owner):
        out=[combine(scale(p,b.c),scale(q,self.c)) for p,q in zip(self.ms,b.ms)]
        out[owner]=combine(out[owner],outer(self.x,b.y),outer(b.x,self.y))
        return Jet(self.c*b.c,[a*b.c+c*self.c for a,c in zip(self.x,b.x)],[a*b.c+c*self.c for a,c in zip(self.y,b.y)],out)
    def inv(self,owner):
        assert self.c
        out=[scale(p,-1/self.c**2) for p in self.ms];out[owner]=combine(out[owner],scale(outer(self.x,self.y),2/self.c**3))
        return Jet(1/self.c,[-a/self.c**2 for a in self.x],[-a/self.c**2 for a in self.y],out)
    def div(self,b,owner):return self.mul(b.inv(owner),owner)
    def actual(self):return combine(*self.ms)

def combine(*Ms):
    M=defaultdict(F)
    for a in Ms:
        for ij,x in a.items():M[ij]+=x
    return {ij:x for ij,x in M.items() if x}
def scale(M,k):return {ij:x*k for ij,x in M.items() if x*k}
def outer(x,y):return {(i,j):a*b for i,a in enumerate(x) if a for j,b in enumerate(y) if b}
def unit(n,i):return [int(i==j) for j in range(n)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))

def source_cases():
    # Actual stationary INPUT local contractions with an extra outgoing linear form,
    # a returning redundant rational expression, and a real mixed output transfer.
    for rr,kk,cc in product(range(2,5),range(3,6),range(1,3)):
        nx,ny=rr*kk,kk*cc
        X=[Jet(rng.randrange(2,6),unit(nx,i),[0]*ny) for i in range(nx)]
        Y=[Jet(rng.randrange(2,6),[0]*nx,unit(ny,j)) for j in range(ny)]
        zero=Jet(0,[0]*nx,[0]*ny);one=Jet(1,[0]*nx,[0]*ny)
        # Processor0 holds X; processor1 holds Y. Y words are incoming to 0.
        msg=X[0].add(X[1]);outgoing=[msg,X[0]]
        # Rational redundant work at processor1; send back, then cancel on processor0.
        reply=msg.div(Y[0],1);cancel=reply.add(reply.scale(-1));assert not cancel.actual()
        # Nonzero true remote contribution, made from a real outgoing linear word.
        remote=X[0].mul(Y[0],1);assert remote.ms[1]
        C=[]
        for i,j in product(range(rr),range(cc)):
            z=zero.add(cancel)
            for l in range(kk):
                z=z.add(remote if i==j==l==0 else X[i*kk+l].mul(Y[l*cc+j],0))
            C.append(z);outgoing.append(z) # genuine mixed bank travels to processor1
        W=Field().ker([m.x for m in outgoing],nx)
        # Make outgoing constraints much smaller than the stationary dimension in these fixtures.
        assert len(W)>=nx-len(outgoing)
        for z,(u,v) in zip(C,product(range(rr),range(cc))):
          for x in W:
            yy=[sum(x[i]*z.actual().get((i,j),0) for i in range(nx)) for j in range(ny)]
            yy0=[sum(x[i]*z.ms[0].get((i,j),0) for i in range(nx)) for j in range(ny)]
            want=[x[u*kk+(j//cc)] if j%cc==v else 0 for j in range(ny)]
            assert yy==yy0==want and all(not sum(x[i]*z.ms[1].get((i,j),0) for i in range(nx)) for j in range(ny));counts['stationary_input_source_cells']+=ny
        counts['stationary_input_tapes']+=1
    # Actual stationary OUTPUT. Incoming mixed contribution from proc1 is mapped
    # into two owned output coordinates, both true product and cancellations.
    for r,h,s in product(range(2,5),range(2,5),range(2,5)):
        nx,ny=r*h,h*s;X=[Jet(rng.randrange(2,6),unit(nx,i),[0]*ny) for i in range(nx)];Y=[Jet(rng.randrange(2,6),[0]*nx,unit(ny,j)) for j in range(ny)];zero=Jet(0,[0]*nx,[0]*ny)
        # First true output partly from other processor, plus a redundant round trip.
        remote=X[0].mul(Y[0],1);u=X[1].div(Y[1],1);w=u.mul(Y[1],0).add(X[1].scale(-1));assert w.c==0 and not w.actual()
        u0=Jet(u.c,u.x,u.y);remote0=Jet(remote.c,remote.x,remote.y);w0=u0.mul(Y[1],0).add(X[1].scale(-1));assert w0.actual()
        C=[];C0=[];lin=[]
        for i,j in product(range(r),range(s)):
            z=zero;local=zero
            for k in range(h):
                if i==j==k==0:z=z.add(remote);local=local.add(remote0)
                else:
                    term=X[i*h+k].mul(Y[k*s+j],0);z=z.add(term);local=local.add(term)
            # Add and subtract an actual redundant nonlinear round-trip. Its real derivative
            # transfer coefficient is included in the extra source and incoming mixed bank.
            if i==0 and j==s-1:z=z.add(w);local=local.add(w0)
            C.append(z);C0.append(local);lin.append(int(i==j==0))
        # The first incoming mixed port has image e_(0,0). The additional incoming
        # rational port from proc1 is confined to the last output of first row.
        secondary=[Y[1].c*int(t==s-1) for t in range(r*s)]
        for z,z0,l,q in zip(C,C0,lin,secondary):
            assert combine(z.actual(),scale(z0.actual(),-1))==combine(scale(remote.actual(),l),scale(u.actual(),q))
            counts["literal_incoming_mixed_maps"]+=1
        W=Field().ker([lin,secondary],r*s)
        for c in W:
            full=combine(*(scale(z.actual(),a) for z,a in zip(C,c)))
            local=combine(*(scale(z.actual(),a) for z,a in zip(C0,c)))
            want={(i*h+k,k*s+j):a for (i,j),a in zip(product(range(r),range(s)),c) if a for k in range(h)}
            assert full==local==want
            counts['stationary_output_source_cells']+=nx*ny
        counts['stationary_output_tapes']+=1

# Exact rational exponent and balanced-as-possible min controls.
def vf(x):return tuple(sum(x)-a for a in x)
def omega(x):
    a,b,c=sorted(map(F,x),reverse=True);return a+b if c*(a+b)<=a*b else (a*b+a*c+b*c)**2/(4*a*b*c)
def optimization():
    for aa in product(range(7),repeat=3):
      A=tuple(map(F,aa));s=vf(A)
      for pi,g in product(range(1,9),range(9)):
        I=[i for i in range(3) if s[i]>pi+g]
        if len(I)!=1:continue
        i=I[0];j,k=sorted([t for t in range(3) if t!=i],key=lambda t:A[t]);m=s[i]-pi;x=min(m/2,A[j]);B=list(A);B[j]=x;B[k]=m-x
        good=g>=A[i]+max(m/2,A[j]-pi,A[k]-pi,0)
        feasible=[]
        for r in range(int(2*m)+1):
            a=F(r,2);b=m-a
            if a<=A[j] and b<=A[k] and A[i]+max(a,b)<=g:
                z=list(A);z[j]=a;z[k]=b;feasible.append(omega(z))
        assert bool(feasible)==good
        if good:
            assert min(feasible)==omega(B) and max(vf(B)[j],vf(B)[k])<=g
            counts['sharp_one_stationary_joint_optima']+=1
        else:counts['infeasible_one_stationary_budgets']+=1

def nonuniform_caps():
    for aa in product(range(7),repeat=3):
      A=tuple(map(F,aa));ss=vf(A)
      for pi,g in product(range(1,8),range(8)):
        I={i for i in range(3) if ss[i]>pi+g}
        if not I:continue
        mm=[max(g,u-pi) for u in ss]
        for i in sorted(I):
          j,k=[l for l in range(3) if l!=i];m=ss[i]-pi
          for x2 in range(2*int(m)+1):
              x=F(x2,2);y=m-x
              cap=(0<=x<=min(A[j],mm[k]-A[i]) and 0<=y<=min(A[k],mm[j]-A[i]))
              B=list(A);B[j]=x;B[k]=y;D=[a-b for a,b in zip(A,B)]
              J1=(min(D)>=0 and sum(D)==pi and all(D[l]==0 for l in I) and all(vf(B)[l]<=g for l in range(3) if l not in I))
              assert cap==J1
              counts['general_stationary_nonuniform_caps']+=1
              if cap:counts['J1_actual_feasible_splits']+=1

if __name__=='__main__':
    subspace_cases();source_cases();optimization();nonuniform_caps();print(json.dumps(dict(counts),sort_keys=True,indent=2))
