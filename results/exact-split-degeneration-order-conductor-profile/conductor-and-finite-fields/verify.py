#!/usr/bin/env python3
import itertools, json, random

# Polynomial arithmetic in t over prime fields and two binary extension fields.
class Field:
    def __init__(self,q,mod=0): self.q=q; self.mod=mod
    def add(self,a,b): return a^b if self.mod else (a+b)%self.q
    def neg(self,a): return a if self.mod else (-a)%self.q
    def mul(self,a,b):
        if not self.mod: return a*b%self.q
        c=0
        while b:
            if b&1:c^=a
            b>>=1; a<<=1
            if a&self.q:a^=self.mod
        return c
    def inv(self,a):
        assert a
        if not self.mod:return pow(a,-1,self.q)
        for b in range(1,self.q):
            if self.mul(a,b)==1:return b
        raise AssertionError('not a field')

def poly(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return tuple(a)

def add(a,b):
    return poly(F.add(a[i] if i<len(a) else 0,b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
def neg(a):return tuple(F.neg(v) for v in a)
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    if not a or not b:return ()
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:c[i+j]=F.add(c[i+j],F.mul(x,y))
    return poly(c)
def prod(a):
    v=(1,)
    for x in a:v=mul(v,x)
    return v
def summ(a):
    v=()
    for x in a:v=add(v,x)
    return v
def val(a):return next((i for i,x in enumerate(a) if x),10**9)
def shift(a,j):return (0,)*j+a if a else ()
def de_shift(a,j):
    assert val(a)>=j
    return a[j:]
def divexact(a,b):
    assert b
    a=list(a);ans=[0]*max(0,len(a)-len(b)+1);iv=F.inv(b[-1])
    while a and len(a)>=len(b):
        k=len(a)-len(b); c=F.mul(a[-1],iv);ans[k]=c
        for i,x in enumerate(b): a[k+i]=F.add(a[k+i],F.neg(F.mul(c,x)))
        while a and not a[-1]:a.pop()
    assert not a
    return poly(ans)
def lab(j):
    a=[0]
    while j:a.append(j%F.q);j//=F.q
    return poly(a)
def weight(d):
    w=0
    while d:w+=d;d//=F.q
    return w
def evalnew(d,z):return prod(sub(z,lab(j)) for j in range(d))
def newpoly(d): # monic polynomial in X, coefficients polynomials in t
    a=[(1,)]
    for j in range(d):
        b=[()]*(len(a)+1);l=neg(lab(j))
        for i,v in enumerate(a):b[i]=add(b[i],mul(v,l));b[i+1]=add(b[i+1],v)
        a=b
    return a

def xmul(a,b):
    c=[()]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=add(c[i+j],mul(x,y))
    return c

def expand_new(indices):
    p=[(1,)]
    for d in indices:p=xmul(p,newpoly(d))
    coeff=[()]*len(p)
    for d in range(len(p)-1,-1,-1):
        coeff[d]=p[d]
        for j,a in enumerate(newpoly(d)):p[j]=sub(p[j],mul(coeff[d],a))
        assert not p[d]
    assert all(not x for x in coeff[:max(indices)])
    return coeff

rng=random.Random(82631)
stats={k:0 for k in ('prefix_actual_polynomial_products','prefix_actual_exact_diagonal','grid_literal_polynomial_entries','grid_weight_divisibilities','grid_diagonal_valuation','adjugate_literal_polynomial_cells','newton_product_interval_and_special_coefficients','tensor_literal_polynomial_cells','tensor_complete_lower_cancellations','tensor_leading_coefficient','grid_independent_profile_counts','rank_one_direct_slice_cells')}
profiles=[]

def audit_prefix():
    q=F.q
    zs=[lab(j) for j in range(1,min(85,q**4))]
    zs+=[shift((1,),5),(),poly([0]+[rng.randrange(q) for _ in range(5)])]
    for d in range(0,21):
        w=weight(d)
        assert val(evalnew(d,lab(d)))==w;stats['prefix_actual_exact_diagonal']+=1
        for z in zs:
            a=evalnew(d,z)
            assert val(a)>=w;stats['prefix_actual_polynomial_products']+=1

def shape(*sizes):return list(itertools.product(*(range(s) for s in sizes)))

def audit_grid(delta,ks):
    n=len(delta);dim=len(delta[0]);delta=sorted(delta,key=lambda a:(sum(a),a))
    S=set(delta)
    assert all(tuple(x-(i==j) for i,x in enumerate(a)) in S for a in delta for j,v in enumerate(a) if v)
    w=[sum(weight(v) for v in a) for a in delta];m=max(w);E=[];U=[]
    for i,b in enumerate(delta):
        row=[];rowu=[]
        for j,a in enumerate(delta):
            e=prod(evalnew(a[r],lab(b[r])) for r in range(dim))
            if any(a[r]>b[r] for r in range(dim)):assert not e
            assert val(e)>=w[j];stats['grid_weight_divisibilities']+=1
            v=de_shift(e,w[j]);assert shift(v,w[j])==e
            if i==j:
                assert val(e)==w[j] and v[0];stats['grid_diagonal_valuation']+=1
            if i<j:assert not v
            row.append(e);rowu.append(v);stats['grid_literal_polynomial_entries']+=1
        E.append(row);U.append(rowu)
    det=prod(U[i][i] for i in range(n));assert det and det[0]
    Adj=[[() for j in range(n)] for i in range(n)]
    for j in range(n):
        for i in range(n):
            top=sub(det if i==j else (),summ(mul(U[i][k],Adj[k][j]) for k in range(i)))
            Adj[i][j]=divexact(top,U[i][i])
    for i in range(n):
        for j in range(n):
            assert summ(mul(U[i][k],Adj[k][j]) for k in range(n))==(det if i==j else ())
            stats['adjugate_literal_polynomial_cells']+=1
    # t^m det(U) E^{-1}, each column an actual regular output factor.
    output=[[shift(Adj[i][j],m-w[i]) for j in range(n)] for i in range(n)]
    for l in range(1,m+1):
        # Distinct weighted monomial lifts are exactly those with >=l.
        selected=[i for i in range(n) if w[i]>=l]
        for j in selected:assert all(val(E[i][j])>=l for i in range(n))
        stats['grid_independent_profile_counts']+=len(selected)
    for k in ks:
        cache={}
        for input_ids in itertools.product(range(n),repeat=k):
            aa=[delta[j] for j in input_ids];target=tuple(sum(a[r] for a in aa) for r in range(dim))
            coeff=[]
            for r in range(dim):
                key=tuple(sorted(a[r] for a in aa))
                if key not in cache:cache[key]=expand_new(key)
                cc=cache[key];coeff.append(cc);stats['newton_product_interval_and_special_coefficients']+=len(cc)
                assert all((c[0] if c else 0)==(j==sum(key)) for j,c in enumerate(cc))
            labprod=[prod(E[j][a] for a in input_ids) for j in range(n)]
            for i,alpha in enumerate(delta):
                exact=prod(coeff[r][alpha[r]] if alpha[r]<len(coeff[r]) else () for r in range(dim))
                literal=summ(mul(output[i][j],labprod[j]) for j in range(n))
                assert literal==shift(mul(det,exact),m)
                assert val(literal)>=m
                assert (literal[m] if len(literal)>m else 0)==(det[0] if alpha==target else 0)
                stats['tensor_literal_polynomial_cells']+=1
                stats['tensor_complete_lower_cancellations']+=m
                stats['tensor_leading_coefficient']+=1
                if k==2:stats['rank_one_direct_slice_cells']+=1
    profiles.append({'field':F.q,'downset':delta,'weights':sorted(w),'conductor':m,'total_degree':max(map(sum,delta)),'arities':ks})

for F in (Field(2),Field(3),Field(4,0b111),Field(5),Field(8,0b1011),Field(101)):
    audit_prefix()
    for n in (1,2,3,5,8):audit_grid(shape(n),(2,3) if n<=5 else (2,))
    for s in ((2,2),(3,2),(4,2),(2,2,2)):
        audit_grid(shape(*s),(2,3) if len(shape(*s))<=4 else (2,))
    audit_grid([(0,0),(1,0),(2,0),(3,0),(0,1),(1,1),(0,2)],(2,))
    audit_grid([a for a in shape(3,3) if sum(a)<=2],(2,))
print(json.dumps({'counts':stats,'profiles':profiles,'total_checks':sum(stats.values()),'fixture':'actual polynomial prefix/Newton/adjugate and full rank-one tensor coefficient identities'},sort_keys=True, separators=(',',':')))
