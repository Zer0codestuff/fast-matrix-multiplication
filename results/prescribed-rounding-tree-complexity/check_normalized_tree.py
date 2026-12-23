#!/usr/bin/env python3
from fractions import Fraction as F
from collections import Counter
from itertools import product
from random import Random
from functools import lru_cache
import json

def pw(e):return F(1<<e) if e>=0 else F(1,1<<(-e))
@lru_cache(None)
def rn(x,p):
    x=F(x)
    if not x:return x
    assert x>0
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<pw(e):e-=1
    step=pw(e-p+1);q=x/step;a,b=divmod(q.numerator,q.denominator)
    return step*(a+(2*b>q.denominator or (2*b==q.denominator and a%2)))
def residue(v,r,m):
    v=F(v);return r+m*(-((r-v)//m))
def chart(p):
    fused=False
    M=2**(p-1);L=M+2;D=pw(-p-4)
    if p==8:
        if fused:a,b,u,h,c=([11,19],[17,25],5,4,23)
        else:a,b,u,h,c=([9,17],[15,23],7,4,23)
    else:
        if fused:
            a=[residue(F(M,9),3,8),residue(F(3*M,16),3,8)]
            b=[9,17];u=residue(F(17*M,200),1,4);c=15
        else:
            a=[residue(F(M,9),7,8),residue(F(3*M,17),7,8)]
            b=[9,17];u=residue(F(113*M,1000),1,4);c=13
        h=(a[1]-a[0])//2
    pairs=[(0,0),(1,0),(0,1),(1,1)]
    raw=[a[x]*b[y] for x,y in pairs]
    J=[(L+v-1)//2 for v in raw]
    C2=[(u+h*x)*(c-8*y) for x,y in pairs]
    assert all(v<2*M for v in C2) or fused
    K=[(j+v-1)//2 for j,v in zip(J,C2)]
    assert all(M<=k<=2*M-3 and k%2==0 for k in K)
    H=(K[1]-K[0])//2
    assert H%2==0 and K[3]==K[1]+K[2]-K[0]
    slots=[(a,b),([u,u+h],[c,c-8]),([1,1],[2*L+1-K[0],2*L+1-K[2]]),([L+1,L+1-H],[1,1])]
    scales=[32*D,32*D,F(1),D]
    return L,D,slots,scales,[M-1,F(2*M-1,2),M+5]
class Tree:
    def __init__(self):self.l=[];self.r=[];self.pa=[];self.size=[];self.height=[]
    def leaf(self):
        v=len(self.l);self.l.append(-1);self.r.append(-1);self.pa.append(-1);self.size.append(1);self.height.append(0);return v
    def join(self,a,b):
        v=len(self.l);self.l.append(a);self.r.append(b);self.pa.append(-1);self.pa[a]=self.pa[b]=v;self.size.append(self.size[a]+self.size[b]);self.height.append(1+max(self.height[a],self.height[b]));return v
    def comb(self,n):
        r=self.leaf()
        for _ in range(n-1):r=self.join(r,self.leaf())
        return r
    def make(self,n,shape,rng):
        if shape=="comb":return self.comb(n)
        if shape=="hybrid":return self.join(self.comb(n//2),self.make(n-n//2,"balanced",rng))
        if n==1:return self.leaf()
        s=n//2 if shape=="balanced" else rng.randrange(1,n)
        return self.join(self.make(s,shape,rng),self.make(n-s,shape,rng))
    def minheight4(self,v):
        Q=[v];out=[]
        while Q:
            x=Q.pop();h=self.height[x]
            if h<4:continue
            if h==4:out.append(x)
            else:Q.extend([self.l[x],self.r[x]])
        return out
    def path(self,v,k,key):
        side=[]
        for _ in range(k):
            a,b=self.l[v],self.r[v];assert a>=0
            v,w=(a,b) if key[a]>=key[b] else (b,a)
            side.append(w)
        return v,side

def thresholds(p,d):
    g=3;C=4*d+g;S0=16*(1+(d-1)*(C-1))+1
    return C,S0*(1<<g)

def compile(T,root,p,n,d):
    L,D,slots,scales,gs=chart(p);g=len(gs);C,S=thresholds(p,d)
    assert T.size[root]>=S
    label=[None]*len(T.l);core=[];chains=[];branch=0;Q=[root];chunks=[]
    cnt=Counter()
    def const(c):return ((F(c)*D,F(c)*D),(F(1),F(1)),0,0)
    clean=const(L+1)
    def fill(v,spec):
        chunks.append((v,spec))
        Q=[v]
        while Q:
            w=Q.pop()
            if T.l[w]<0:assert label[w] is None;label[w]=spec
            else:Q.extend([T.l[w],T.r[w]])
    def f(t,l):
        return [(tuple(F(a)*s for a in aa),tuple(F(b)*D/s for b in bb),t,l) for (aa,bb),s in zip(slots,scales)]
    G=[const(c) for c in gs]
    def ops(t):return [z for l in range(d) for z in f(t,l)]+G
    while Q:
        v=Q.pop();a,b=T.l[v],T.r[v]
        if min(T.size[a],T.size[b])>=S:branch+=1;Q.extend([a,b])
        elif max(T.size[a],T.size[b])<S:core.append(v)
        else:
            side=[]
            while True:
                a,b=T.l[v],T.r[v]
                if min(T.size[a],T.size[b])>=S or max(T.size[a],T.size[b])<S:break
                v,w=(a,b) if T.size[a]>=T.size[b] else (b,a);side.append(w)
            chains.append(side);Q.append(v)
    r=len(core);z=sum(map(len,chains));cap=r+sum(len(c)//C for c in chains)
    assert branch==r-1 and len(chains)<=2*r-1 and T.size[root]<=2*S*r+S*z
    if T.size[root]>=4*n*S*C:assert cap>=n;cnt["universal_capacity_instances"]+=1
    if cap<n:return None
    def place_path(v,words):
        bottom,side=T.path(v,len(words),T.height);fill(bottom,clean)
        for w,sp in zip(reversed(side),words):fill(w,sp)
    def candidate(v,t):
        assert T.size[v]>=S
        if T.height[v]>=C:
            cnt["serial_candidate_routes"]+=1;place_path(v,ops(t));return
        cnt["distributed_candidate_routes"]+=1
        U,shift=T.path(v,g,T.size);selected=T.minheight4(U)[:d];assert len(selected)==d
        where={v:l for l,v in enumerate(selected)};active=set()
        for v in selected:
            while v not in active:
                active.add(v)
                if v==U:break
                v=T.pa[v]
        Q=[U]
        while Q:
            v=Q.pop()
            if v in where:place_path(v,f(t,where[v]))
            else:
                for w in [T.l[v],T.r[v]]:
                    if w in active:Q.append(w)
                    else:fill(w,clean)
        for w,sp in zip(reversed(shift),G):fill(w,sp)
    t=0
    for v in core:
        if t<n:candidate(v,t);t+=1
        else:fill(v,clean)
    for side in chains:
        k=min(n-t,len(side)//C)
        words=[]
        for i in range(k):words.extend(ops(t));t+=1
        cnt["chain_candidate_routes"]+=k
        for i,w in enumerate(reversed(side)):fill(w,words[i] if i<len(words) else clean)
    assert t==n and all(label[i] is not None for i,a in enumerate(T.l) if a<0)
    depth=[0]*len(T.l)
    for v in reversed(range(len(T.l))):
        if T.l[v]>=0:depth[T.l[v]]=depth[T.r[v]]=depth[v]+1
    coeff={}
    # Every replicated side subtree's total root-relative weight equals 2^-depth[v].
    # Verify formal exact-weighted x,y,xy coefficients for raw unrounded products.
    for v,(aa,bb,t,l) in chunks:
        dx=aa[1]-aa[0];dy=bb[1]-bb[0]
        if not(dx or dy):continue
        w=pw(-depth[v])
        for k,z in enumerate((dx*bb[0],aa[0]*dy,dx*dy)):
            key=t,l,k
            coeff[key]=coeff.get(key,F(0))+w*z
            cnt["exact_weighted_raw_coeff_terms"]+=1
    assert all(v==0 for v in coeff.values()),(p,d,n,coeff)
    cnt["exact_weighted_zero_coefficients"]+=len(coeff)
    return label,cnt

rng=Random(882101);cnt=Counter()
for p in (8,11,24,53,113):
    for d,n in ((1,3),(2,2),(4,3)):
        C,S=thresholds(p,d)
        for shape in ("comb","balanced","hybrid","random"):
            N=4*n*S*C if (d==1 and p==8) else 3*n*S
            T=Tree();root=T.make(N,shape,rng)
            result=compile(T,root,p,n,d)
            if result is None:continue
            label,local=result;cnt.update(local);cnt["trees"]+=1;cnt[shape+"_trees"]+=1
            L,D,*_=chart(p)
            emin={8:-126,11:-14,24:-126,53:-1022,113:-16382}[p];mn=pw(emin)
            leaves=[i for i,a in enumerate(T.l) if a<0]
            uniq=set(label[i] for i in leaves)
            for aa,bb,t,l in uniq:
                for x,y in product(range(2),repeat=2):
                    for z in [aa[x],bb[y],rn(aa[x]*bb[y],p)]:
                        assert mn<=z<=1 and rn(z,p)==z
                        cnt["raw_and_product_checks"]+=1
            # Explicit factors are affine in X[i,l],Y[j,l] (one bit each).
            for trial in range(2):
                X,Y,Z=[[[rng.randrange(2) for l in range(d)] for i in range(n)] for _ in range(3)]
                for i,j in product(range(n),repeat=2):
                    val=[None]*len(label)
                    raw={}
                    for sp in uniq:
                        aa,bb,t,l=sp;x=X[i][l]*Z[t][l];y=Y[j][l]
                        A=aa[0]+(aa[1]-aa[0])*Z[t][l]*X[i][l]
                        B=bb[0]+(bb[1]-bb[0])*Y[j][l]
                        assert A==aa[x] and B==bb[y]
                        raw[sp]=rn(A*B,p);cnt["affine_chart_checks"]+=1
                    for w in range(len(T.l)):
                        a,b=T.l[w],T.r[w]
                        if a<0:
                            val[w]=raw[label[w]];cnt["affine_leaf_checks"]+=1
                        else:
                            z=val[a] if val[a]==val[b] else rn((val[a]+val[b])/2,p)
                            assert mn<=z<=1
                            val[w]=z;cnt["rounded_nodes"]+=1
                    yes=any(not any(X[i][l]*Y[j][l]*Z[t][l] for l in range(d)) for t in range(n))
                    assert val[root]==(L+(not yes))*D,(p,d,n,N,shape,i,j,yes,val[root])
                    cnt["decoded_cells"]+=1
assert all(cnt[x]>0 for x in ("serial_candidate_routes","distributed_candidate_routes","chain_candidate_routes","universal_capacity_instances"))
print(json.dumps(dict(sorted(cnt.items())),indent=2))
