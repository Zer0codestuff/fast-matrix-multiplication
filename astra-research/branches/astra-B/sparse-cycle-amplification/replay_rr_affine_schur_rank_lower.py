#!/usr/bin/env python3
"""Independent exact controls for the low-Schur branch and the robust
quotient bound; these exercise proof interfaces, not an optimal rank."""
from itertools import product,combinations
from pathlib import Path
import json

class Field:
    def __init__(self,p):self.p=p
    def add(self,a,b):return a^b if self.p in (4,8) else (a+b)%self.p
    def neg(self,a):return a if self.p in (4,8) else -a%self.p
    def mul(self,a,b):
        if self.p not in (4,8):return a*b%self.p
        c=0
        while b:
            if b&1:c^=a
            a<<=1
            if a&self.p:a^=(7 if self.p==4 else 11)
            b>>=1
        return c
    def inv(self,x):return next(i for i in range(1,self.p) if self.mul(x,i)==1)
    def sum(self,V):
        x=0
        for y in V:x=self.add(x,y)
        return x
    def pow(self,x,n):
        s=1
        for _ in range(n):s=self.mul(s,x)
        return s
    def scale(self,s,x):return tuple(self.mul(s,a) for a in x)
    def plus(self,x,y):return tuple(self.add(a,b) for a,b in zip(x,y))
    def dot(self,x,y):return self.sum(self.mul(a,b) for a,b in zip(x,y))
    def had(self,a,b):return tuple(self.mul(x,y) for x,y in zip(a,b))
    def rref(self,L):
        basis={}
        for u in L:
            v=self.reduce(u,basis)
            i=next((i for i,x in enumerate(v) if x),None)
            if i is not None:basis[i]=self.scale(self.inv(v[i]),v)
        for i in sorted(basis,reverse=True):
            for j in sorted(k for k in basis if k<i):
                basis[j]=self.plus(basis[j],self.scale(self.neg(basis[j][i]),basis[i]))
        return basis
    def reduce(self,v,B):
        v=list(v)
        for i,b in sorted(B.items()):
            if v[i]:
                z=self.neg(v[i])
                for j in range(i,len(v)):
                    if b[j]:v[j]=self.add(v[j],self.mul(z,b[j]))
        return tuple(v)
    def null(self,L,n):
        B=self.rref(L)
        return [tuple((int(i==j) if i not in B else self.neg(B[i][j]))
                      for i in range(n)) for j in range(n) if j not in B]
    def left_null(self,L):
        if not L:return []
        return self.null(zip(*L),len(L))
    def lspace_sum(self,L,n):
        y=(0,)*n
        for z in L:y=self.plus(y,z)
        return y

unit=lambda n,i:tuple(int(j==i) for j in range(n))
tile=lambda x,q,f:tuple(f.mul(a,b) for a in x for b in q)

def block_fixture(p):
    f=Field(p);n=6
    edges=[(0,0),(1,1),(2,2),(3,3),(4,4),(4,5),(5,4),(5,5)]
    E=len(edges)
    terms=[(unit(2*n,2*a+s),unit(2*n,2*j+s),unit(E,e))
           for e,(a,j) in enumerate(edges) for s in range(2)]
    # A two-term zero relation gives genuinely different W'(t) spaces.
    a=unit(2*n,4)
    b=f.plus(unit(2*n,0),unit(2*n,3))
    c=unit(E,3)
    terms.extend(((a,b,c),(a,b,f.scale(f.neg(1),c))))
    R=len(terms)
    u0=(1,)*n; u1=tuple(range(1,n+1))
    A=lambda x:tuple(f.dot(a,x) for a,b,c in terms)
    B=lambda x:tuple(f.dot(b,x) for a,b,c in terms)
    def W(x):return f.lspace_sum((f.scale(p,c) for p,(a,b,c) in zip(x,terms)),E)
    supports=[];spaces=[]; rhos=[]
    for t in (1,2,3):
        pp=(1,t);qq=(f.neg(t),1)
        ax=[A(tile(unit(n,j),pp,f)) for j in range(n)]
        bx=[B(tile(unit(n,j),qq,f)) for j in range(n)]
        J=f.rref([f.had(A(tile(u0,pp,f)),x) for x in bx])
        quotient=[f.reduce(f.had(A(tile(u1,pp,f)),x),J) for x in bx]
        C=f.left_null(quotient)
        rhos.append(n-len(C))
        spaces.append(tuple(f.rref(C).values()))
        assert rhos[-1]==3
        assert all(not any(W(f.had(a,f.lspace_sum(
                   (f.scale(x,b) for x,b in zip(v,bx)),R)))) for a,v in product(ax,C))
        S=f.rref(f.had(a,f.lspace_sum((f.scale(x,b) for x,b in zip(v,bx)),R))
                 for a,v in product(ax,C))
        # RREF test for stabilizer: the support of any RREF row has to
        # stay together because each row has a unique pivot signature.
        groups=[]
        for v in S.values():
            J0={i for i,x in enumerate(v) if x}
            overlaps=[I0 for I0 in groups if I0&J0]
            groups=[I0 for I0 in groups if not (I0&J0)]
            J0|=set().union(*overlaps)
            groups.append(J0)
        partition=tuple(sorted(tuple(sorted(x)) for x in groups))
        for I in partition:
            assert len(f.rref([terms[i][2] for i in I]))<len(I)
        supports.append(partition)
    assert supports[0]==supports[1]==supports[2]
    assert len(set(spaces))==3
    P=f.null([x for S0 in spaces for x in f.null(S0,n)],n)
    assert len(P)==2
    lane_tests=0
    kept=[True]*R
    Cprime=f.rref(W(f.had(A(tile(unit(n,i),(1,0),f)),B(tile(v,(1,0),f))))
                   for i,v in product(range(n),P))
    piv=[]
    for j,(aa,bb,c) in enumerate(terms):
        if any(f.reduce(c,Cprime)):
            Cprime=f.rref(list(Cprime.values())+[c]); piv.append(j);kept[j]=False
    assert len(Cprime)==E and len(piv)==E-len(P)
    empty_with_survivor=0
    for I in supports[0]:
        assert any(kept[i] for i in I)
        empty=True
        for x,v in product(range(n),P):
            A0=A(tile(unit(n,x),(1,0),f));A1=A(tile(unit(n,x),(0,1),f))
            B0=B(tile(v,(1,0),f));B1=B(tile(v,(0,1),f))
            x00=f.lspace_sum((f.scale(f.mul(A0[j],B0[j]),terms[j][2]) for j in I),E)
            x01=f.lspace_sum((f.scale(f.mul(A0[j],B1[j]),terms[j][2]) for j in I),E)
            x10=f.lspace_sum((f.scale(f.mul(A1[j],B0[j]),terms[j][2]) for j in I),E)
            x11=f.lspace_sum((f.scale(f.mul(A1[j],B1[j]),terms[j][2]) for j in I),E)
            assert not any(x01) and not any(x10) and x00==x11
            empty=empty and not any(x00)
            lane_tests+=1
        empty_with_survivor+=int(empty)
    assert empty_with_survivor>=2
    return {"field_order":p,"rho":rhos,"triple_intersection_dimension":len(P),
            "different_charts":len(set(spaces)),"schur_blocks":list(map(list,supports[0])),
            "all_block_lane_test_count":lane_tests,"quotient_pivots":piv,
            "empty_restricted_blocks_with_surviving_slots":empty_with_survivor}

def robust_fixture():
    Q=4;f=Field(17);k=Field(4)
    pts=list(product(range(Q),repeat=2)); n=len(pts)
    edges=[(i,j) for i,(a,b) in enumerate(pts) for j,(x,y) in enumerate(pts) if y==k.add(k.mul(a,x),b)]
    E=len(edges);d=Q-1
    # Deliberately kill an entire physical column, plus a mixed output
    # direction on two other columns that remain in C'.
    to_kill=[unit(E,e) for e,(a,j) in enumerate(edges) if j==3]
    mapped=[next(e for e,(a,j) in enumerate(edges) if j==v) for v in (4,5)]
    H=f.rref(to_kill+[f.plus(unit(E,mapped[0]),unit(E,mapped[1]))])
    h=len(H)
    P=f.null([f.plus(unit(n,0),f.scale(-1,unit(n,1))),unit(n,2)],n)
    # Discard paid terms that vanish in this output quotient, thereby
    # genuinely losing some wrong-lane B encoding directions.
    terms=[(unit(2*n,2*a+s),unit(2*n,2*j+s),c)
           for e,(a,j) in enumerate(edges) for s in range(2)
           for c in (f.reduce(unit(E,e),H),) if any(c)]
    R=len(terms)
    def A(a):return tuple(f.dot(x,a) for x,y,z in terms)
    def B(b):return tuple(f.dot(y,b) for x,y,z in terms)
    def W(t):return f.lspace_sum((f.scale(x,z) for x,(a,b,z) in zip(t,terms)),E)
    a0=A((1,1)*n); a1=A((0,1)*n)
    ai=[A(tile(tuple(f.pow(v,i) for v in range(n)),(1,1),f)) for i in range(1,d+1)]
    wrong=[B(tile(v,(16,1),f)) for v in P]
    moved=[B(tile(v,(1,0),f)) for v in P]
    J=f.rref(f.had(a0,b) for b in wrong)
    lost=len(P)-len(J)
    assert lost==1 and lost*Q<=h, (lost, h, len(P), len(J), len(terms), len(edges))
    F=[[f.reduce(f.had(a,b),J) for b in wrong] for a in ai]
    G=[f.reduce(f.plus(f.had(a1,b),f.scale(-1,f.had(a0,c))),J) for b,c in zip(wrong,moved)]
    assert all(not any(W(v)) for v in list(J.values())+sum(F,[])+G)
    zeros=(0,)*R
    Hsk=[]
    for i,j in combinations(range(d),2):
        for v in range(len(P)):
            c=[zeros]*d;c[i]=F[j][v];c[j]=f.scale(-1,F[i][v])
            Hsk.append(sum(c,()))
    Phi=[zeros+v for v in Hsk]
    for i in range(d):
        for v in range(len(P)):
            x=[zeros]*d;x[i]=f.scale(-1,G[v])
            Phi.append(F[i][v]+sum(x,()))
    rphi=len(f.rref(Phi));rh=len(f.rref(Hsk))
    deficit=d*len(P)+rh-rphi
    assert 0<deficit<=h
    return {"label_order":Q,"data_prime":17,"right_subspace_dimension":len(P),
            "output_loss":h,"lost_wrong_lane_directions":lost,"skew_x_kernel_deficit":deficit,
            "rank_phi":rphi,"rank_H":rh}

out={"block_and_survival_controls":[block_fixture(11),block_fixture(8)],
     "output_loss_control":robust_fixture()}
Path(__file__).with_name("RR-AFFINE-SCHUR-RANK-LOWER-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
