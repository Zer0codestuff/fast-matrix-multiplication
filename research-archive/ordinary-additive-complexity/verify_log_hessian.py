#!/usr/bin/env python3
"""Finite exact replay of Euler Hessian gate identities and projected convolution Koszul blocks."""
from itertools import combinations
from math import comb
import random,json

class Field:
    def __init__(self,p):self.p=p;self.q=p if p else 4 # p=0 denotes GF(4), characteristic 2
    def add(self,a,b):return (a+b)%self.p if self.p else a^b
    def neg(self,a):return (-a)%self.p if self.p else a
    def sub(self,a,b):return self.add(a,self.neg(b))
    def mul(self,a,b):
        if self.p:return a*b%self.p
        z=0
        while b:
            if b&1:z^=a
            a<<=1;b>>=1
            if a&4:a^=7
        return z
    def inv(self,a):
        assert a
        return next(b for b in range(1,self.q)if self.mul(a,b)==1)
    def div(self,a,b):return self.mul(a,self.inv(b))
    def sums(self,v):
        a=0
        for b in v:a=self.add(a,b)
        return a
    def fromint(self,n):return n%self.p if self.p else n%2

def rank(M,F):
    P={}
    for r in M:
        q=dict(r)
        while q:
            h=min(q);v=q[h]
            if h not in P:
                P[h]={k:F.div(x,v)for k,x in q.items()};break
            for k,x in P[h].items():
                b=F.sub(q.get(k,0),F.mul(v,x))
                if b:q[k]=b
                else:q.pop(k,None)
    return len(P)

def matmul(A,B,F):return [[F.sums(F.mul(x,y)for x,y in zip(r,c))for c in zip(*B)]for r in A]
def tr(A):return [list(r)for r in zip(*A)]
def outer(a,b,F):return [[F.mul(x,y)for y in b]for x in a]
def sc(A,c,F):return [[F.mul(c,x)for x in r]for r in A]
def ma(A,B,F):return [[F.add(x,y)for x,y in zip(r,s)]for r,s in zip(A,B)]
def ms(A,B,F):return ma(A,sc(B,F.neg(1),F),F)
def va(a,b,F):return [F.add(x,y)for x,y in zip(a,b)]
def vs(a,b,F):return [F.sub(x,y)for x,y in zip(a,b)]
def vc(a,w,F):return [F.mul(x,w)for x in a]

def gate_replay(F,seed):
    rng=random.Random(seed);d=5;gates=[];rankones=[];coef=[]
    # value, first Euler derivative, second Euler derivative, log gradient, log Hessian
    def put(v,L,Q,logs,coeff):
        g=vc(L,F.inv(v),F);H=ms(sc(Q,F.inv(v),F),outer(g,g,F),F)
        g0,H0=logs;assert g==g0 and H==H0
        S=[[0]*d for _ in range(d)]
        for k,w in coeff.items():S=ma(S,sc(rankones[k],w,F),F)
        assert S==H;gates.append((v,L,Q,g,H));coef.append(dict(coeff))
    for i in range(d):
        v=rng.randrange(1,F.q);L=[0]*d;L[i]=v;Q=[[0]*d for _ in range(d)];Q[i][i]=v;g=[0]*d;g[i]=1;H=[[0]*d for _ in range(d)];put(v,L,Q,(g,H),{})
    def cp(a,b,x=1,y=1):
        c={}
        for k,v in a.items():c[k]=F.mul(x,v)
        for k,v in b.items():c[k]=F.add(c.get(k,0),F.mul(y,v))
        return {k:v for k,v in c.items()if v}
    rejected=0;counts=[0]*4
    for k in range(100):
        i=rng.randrange(len(gates));j=rng.randrange(len(gates));op=rng.randrange(4)
        a,U,Q,ga,Ha=gates[i];b,V,R,gb,Hb=gates[j];ci,cj=coef[i],coef[j]
        if op in (0,1):
            sig=1 if op==0 else F.neg(1);c=F.add(a,F.mul(sig,b))
            if not c:rejected+=1;continue # test points where this gate would be zero (rational proof uses nonzero symbolic f)
            L=va(U,vc(V,sig,F),F);Z=ma(Q,sc(R,sig,F),F);w=F.div(a,c);v=F.sub(1,w)
            g=va(vc(ga,w,F),vc(gb,v,F),F);dlt=vs(ga,gb,F);B=outer(dlt,dlt,F);rankones.append(B);H=ma(ma(sc(Ha,w,F),sc(Hb,v,F),F),sc(B,F.mul(w,v),F),F);cc=cp(ci,cj,w,v)
            if F.mul(w,v):cc[len(rankones)-1]=F.mul(w,v)
        else:
            if op==3:
                inv=F.inv(b);inv2=F.mul(inv,inv);inv3=F.mul(inv2,inv);W=vc(V,F.neg(inv2),F);S=ms(sc(outer(V,V,F),F.mul(F.fromint(2),inv3),F),sc(R,inv2,F),F);b,V,R=inv,W,S;gb=vc(gb,F.neg(1),F);Hb=sc(Hb,F.neg(1),F);cj={k:F.neg(x)for k,x in cj.items()}
            c=F.mul(a,b);L=va(vc(U,b,F),vc(V,a,F),F);Z=ma(ma(sc(Q,b,F),sc(R,a,F),F),ma(outer(U,V,F),outer(V,U,F),F),F);g=va(ga,gb,F);H=ma(Ha,Hb,F);cc=cp(ci,cj)
        put(c,L,Z,(g,H),cc);counts[op]+=1
    return {'ops':counts,'zero_point_rejections':rejected,'rankone_sources':len(rankones),'gates':len(gates)}

def convolution_koszul(t,F):
    q=2*t-1;s=t-1;A=list(combinations(range(q),s));C=list(combinations(range(q),s+1));AI={v:i for i,v in enumerate(A)};CI={v:i for i,v in enumerate(C)};rows=[{}for _ in range(t*len(C))]
    for j in range(t):
        for I,k in AI.items():
            for i in range(t):
                v=i+j
                if v in I:continue
                J=tuple(sorted(I+(v,)));sign=F.fromint((-1)**sum(x<v for x in I));rows[i*len(C)+CI[J]][j*len(A)+k]=sign
    assert len(rows)==t*comb(q,s);r=rank(rows,F);assert r==len(rows)
    return len(rows)

def mm_replay(n,F):
    t=n-1;bs=[1]*n;sum0=F.sums(bs)
    if not sum0:
        if F.q==2:return None # covered in GF4 for even n
        bs[-1]=2
    s=F.sums(bs);assert s;w=[F.div(b,s)for b in bs]
    Pp=ms([[w[i]if i==j else 0 for j in range(t)]for i in range(t)],outer(w[:t],w[:t],F),F)
    assert rank(({j:x for j,x in enumerate(r)if x}for r in Pp),F)==t
    d=2*t*t;H=[]
    for i in range(n):
        for j in range(n):
            # Independently form target logarithmic Hessian from the monomial exponents.
            M=[[0]*d for _ in range(d)];g=[0]*d
            for k in range(n):
                supp=[]
                if k<t and i<t:supp.append(i*t+k)
                if k<t and j<t:supp.append(t*t+j*t+k)
                for a in supp:
                    g[a]=F.add(g[a],w[k])
                    for b in supp:M[a][b]=F.add(M[a][b],w[k])
            H.append(ms(M,outer(g,g,F),F))
    visits=0
    for z in range(2*t-1):
        D=[[1 if i+j==z else 0 for j in range(t)]for i in range(t)];C=[r+[F.neg(F.sums(r))]for r in D];C.append([F.neg(F.sums(c))for c in zip(*C)])
        assert all(not F.sums(r)for r in C) and all(not F.sums(c)for c in zip(*C))
        M=[[0]*d for _ in range(d)]
        for i in range(n):
            for j in range(n):
                if C[i][j]:M=ma(M,sc(H[i*n+j],C[i][j],F),F)
        for a in range(d):
            for b in range(d):
                J,K=divmod(a%(t*t),t);L,R=divmod(b%(t*t),t)
                x=F.mul(D[J][L],Pp[K][R])if (a//(t*t))!=(b//(t*t))else 0
                assert x==M[a][b];visits+=1
    k=convolution_koszul(t,F);big=2*t*k;den=comb(2*t-2,t-1);assert big%den==0 and big//den==(4*n-6)*(n-1)
    return {'n':n,'field_order':F.q,'char':F.p or 2,'projection_coefficients':visits,'convolution_matrix_rank':k,'projected_full_rank':big,'each_rankone_rank_cap':den,'add_lower':big//den}

def rectangular_koszul(a,b,p,F):
    q=a+b-1;A=list(combinations(range(q),p));C=list(combinations(range(q),p+1));CI={v:i for i,v in enumerate(C)}
    rows=[{}for _ in range(a*len(C))]
    for j in range(b):
        for k,I in enumerate(A):
            for i in range(a):
                v=i+j
                if v not in I:
                    J=tuple(sorted(I+(v,)));sign=F.fromint((-1)**sum(x<v for x in I))
                    rows[i*len(C)+CI[J]][j*len(A)+k]=sign
    return rank(rows,F),b*len(A),a*len(C)

def rectangular_replay(u,v,w,F):
    a,b,h=u-1,w-1,v-1
    assert a<=b
    bs=[1]*v
    if not F.sums(bs):
        if F.q==2:return None
        bs[-1]=2
    total=F.sums(bs);assert total;ww=[F.div(x,total)for x in bs]
    P=ms([[ww[i]if i==j else 0 for j in range(h)]for i in range(h)],outer(ww[:h],ww[:h],F),F)
    assert rank(({j:x for j,x in enumerate(r)if x}for r in P),F)==h
    q=a+b-1;s=a-1
    f,fx,fy=rectangular_koszul(a,b,s,F);g,gx,gy=rectangular_koszul(b,a,s,F)
    assert f==fx==fy and g==gx
    gg,ggx,ggy=rectangular_koszul(b,a,b-1,F)
    assert gg==ggx==ggy
    rk=h*(f+g);cap=comb(q-1,s);num=h*(a+b)*q
    lb=(rk+cap-1)//cap;assert lb==(num+b-1)//b
    # Construct every raw mixed block independently from monomial exponent moments.
    # This checks both the border transfer (all u,w rows retained) and rectangular projected count.
    raw_A=u*h;raw_B=w*h;cross=[]
    for i in range(u):
        for j in range(w):
            z=[[0]*raw_B for _ in range(raw_A)];L=[0]*raw_A;R=[0]*raw_B
            for k in range(h):L[i*h+k]=ww[k];R[j*h+k]=ww[k];z[i*h+k][j*h+k]=ww[k]
            M=ms(z,outer(L,R,F),F)
            for x in range(raw_A):
                for y in range(raw_B):
                    i1,k=divmod(x,h);j1,l=divmod(y,h)
                    assert M[x][y]==(P[k][l]if (i1,j1)==(i,j)else 0)
            cross.append(M)
    visits=0
    for z in range(q):
        D=[[int(i+j==z)for j in range(b)]for i in range(a)];C=[r+[F.neg(F.sums(r))]for r in D];C.append([F.neg(F.sums(c))for c in zip(*C)])
        assert all(not F.sums(r)for r in C)and all(not F.sums(c)for c in zip(*C))
        M=[[0]*(b*h)for _ in range(a*h)]
        for i in range(u):
            for j in range(w):
                if C[i][j]:
                    H=cross[i*w+j]
                    M=ma(M,sc([r[:b*h]for r in H[:a*h]],C[i][j],F),F)
        for x in range(a*h):
            for y in range(b*h):
                i,k=divmod(x,h);j,l=divmod(y,h)
                assert M[x][y]==F.mul(D[i][j],P[k][l]);visits+=1
    return {'format':[u,v,w],'field':F.q,'paired_koszul_rank':rk,'rankone_cap':cap,'lower':lb,'coefficient_checks':u*w*raw_A*raw_B+visits}

def mixed_transfer(F,seed):
    rng=random.Random(seed);d,e,q=4,3,7;x=[rng.randrange(1,F.q)for _ in range(d)];y=[rng.randrange(1,F.q)for _ in range(e)]
    checks=0;good=0
    for _ in range(q):
        C=[[rng.randrange(F.q)for _ in range(e)]for _ in range(d)]
        # Literal Euler jets of the nonzero bilinear monomials.
        M=[[F.mul(F.mul(c,xx),yy)for c,yy in zip(r,y)]for r,xx in zip(C,x)]
        value=F.sums(F.sums(r)for r in M)
        if not value:continue
        L=[F.sums(r)for r in M];R=[F.sums(c)for c in zip(*M)]
        gx=vc(L,F.inv(value),F);gy=vc(R,F.inv(value),F)
        Q=ms(sc(M,F.inv(value),F),outer(gx,gy,F),F)
        rebuilt=sc(ma(Q,outer(gx,gy,F),F),value,F)
        for i in range(d):
            for j in range(e):
                assert F.div(F.div(rebuilt[i][j],x[i]),y[j])==C[i][j];checks+=1
        good+=1
    return good,checks

def main():
    M=[];G=[];R=[];T=[0,0]
    for F0 in (2,0,3,5,7):
        F=Field(F0)
        for seed in range(10):G.append(dict(q=F.q,**gate_replay(F,310+seed)))
        for n in range(2,7):
            r=mm_replay(n,F)
            if r:M.append(r)
        for u,v,w in ((2,2,3),(2,3,4),(3,3,4),(3,4,5),(4,3,5),(3,2,6)):
            r=rectangular_replay(u,v,w,F)
            if r:R.append(r)
        for seed in range(10):
            d,e=mixed_transfer(F,700+seed);T[0]+=d;T[1]+=e
    assert any(r['char']==2 and r['n']%2==0 for r in M)
    print(json.dumps({'status':'PASS','gate_fixtures':len(G),'accepted_ops':sum(sum(r['ops'])for r in G),'point_zero_rejections':sum(r['zero_point_rejections']for r in G),'projection_fixtures':len(M),'coefficient_visits':sum(r['projection_coefficients']for r in M),'rows':M,'rectangular_fixtures':len(R),'rectangular_coefficient_checks':sum(r['coefficient_checks']for r in R),'rectangular_rows':R,'mixed_transfer_forms':T[0],'mixed_transfer_coefficient_checks':T[1]},indent=2))
if __name__=='__main__':main()
