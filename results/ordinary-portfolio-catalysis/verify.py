#!/usr/bin/env python3
from json import dumps
from math import comb

def valence_and_native():
    from collections import Counter
    from itertools import product
    from json import dumps
    
    def add(A,B):
        C=Counter(A)
        for k,v in B.items(): C[k]+=v
        return Counter({k:v for k,v in C.items() if v})
    
    def mul(A,B):
        C=Counter()
        for (i,k),v in A.items():
            for (j,h),w in B.items(): C[i+j,k+h]+=v*w
        return C
    
    def prefs(A,B,j,h):
        U=[(k,v) for (a,k),v in A.items() if a==j]
        V=[(k,v) for (a,k),v in B.items() if a==j]
        n=min(k for k,v in U+V); m=max(k for k,v in U+V)
        C=Counter(dict(V)); C.subtract(dict(U))
        carry=[0]*h
        visits=0
        for k in range(n,m+1):
            carry[k%h]+=C[k]
            assert carry[k%h]>=0
            visits+=1
        return carry,visits
    
    visits=products=extra_blocks=0
    for J in range(1,7):
        A=Counter({(0,2):1})
        A.update({(j,0):1 for j in range(1,J+1)})
        B=Counter({(0,0):1,(J,2):1})
        B.update({(j,1):1 for j in range(1,J+1)})
        E=Counter({(0,0):1})
        for j in range(1,J+1):
            X,Y=mul(A,E),mul(B,E)
            if j==1:
                assert min(k for d,k in X if d==1)<min(k for d,k in Y if d==1)
            vals=sorted(set(k for d,k in X|Y if d==j))
            s=0; check={}
            for i in range(vals[0],vals[-1]+1):
                s+=Y[j,i]-X[j,i]
                if s<0: check[i]=-s
            E.update({(j,k):v for k,v in check.items()})
            E[j,vals[0]-3]+=1; E[j,vals[-1]+3]+=1
            X,Y=mul(A,E),mul(B,E)
            assert min(k for d,k in Y if d==j)<min(k for d,k in X if d==j)
            assert max(k for d,k in Y if d==j)<max(k for d,k in X if d==j)
            carry,n=prefs(X,Y,j,1)
            visits+=n
            assert carry==[int(j==J)]
        mod=2**(J+1); h=1
        while pow(3,h,mod)!=1: h+=1
        E=mul(E,Counter({(0,k):1 for k in range(h)}))
        shift=-min(k for j,k in E)
        assert shift>=0
        E={(j,k+shift):v for (j,k),v in E.items()}
        for Z in (Counter({(0,0):1}),Counter({(1,0):1,(2,1):1,(2,0):1,(5,2):1})):
            X,Y=mul(A,mul(E,Z)),mul(B,mul(E,Z))
            z0=min(j for (j,k) in Z)
            # Cancel all exact common widths to emulate mixed removals.
            common=X&Y; X-=common; Y-=common
            for j in range(z0,z0+J+1):
                xx={k:v for (a,k),v in X.items() if a==j}
                yy={k:v for (a,k),v in Y.items() if a==j}
                if not xx:
                    assert sum(yy.values())>=0
                    continue
                carry,n=prefs(X,Y,j,h)
                visits+=n; assert sum(carry)==(h*Z[z0,0] if j==z0+J else 0)
                for r in range(h):
                    a=sorted(k for k,n in xx.items() if k%h==r for _ in range(n))
                    b=sorted(k for k,n in yy.items() if k%h==r for _ in range(n))
                    assert len(a)<=len(b)
                    for k,l in zip(a,b):
                        assert l<=k and pow(3,k,mod)==pow(3,l,mod)
                        products+=1
            extra_blocks+=1
    
    # Pure equal-count native width-15 witness.
    A=(6,9); B=(2,2,3,8); C=(1,2)
    core=sorted(a*c for a,c in product(A,C))
    fine=((6,),(4,3,2),(8,4),(16,2))
    assert all(sum(b)==a for a,b in zip(core,fine))
    assert Counter(b for row in fine for b in row)==Counter(b*c for b,c in product(B,C))
    labels={}; decode={}; expected=Counter(); k=0
    for i,row in enumerate(fine):
        offset=0
        for b in row:
            for j in range(b): labels[i,offset+j]=k,j
            for j,l in product(range(b),repeat=2):
                decode[i,offset+j,offset+l]=k,j,l
                expected[(k,j),(k,l),(k,j,l)]=1
            k+=1; offset+=b
    actual=Counter()
    for i,a in enumerate(core):
        for j,l in product(range(a),repeat=2):
            if (i,j,l) in decode:
                actual[labels[i,j],labels[i,l],decode[i,j,l]]+=1
    assert actual==expected
    return {"local_exact_prefixes":visits,"local_congruent_matches":products,"locally_amplified_cases":extra_blocks,"max_count_tie_levels":6,"ordered_width15_witness_coefficients":len(actual)}

def unit_radix():
    from collections import Counter, defaultdict
    from fractions import Fraction as F
    from itertools import product
    from json import dumps
    from math import lcm
    
    def residue(x,m):
        x=F(x)
        return (x.numerator * pow(x.denominator,-1,m))%m
    
    def floor_log(x,t):
        v=F(1); k=0
        assert x>=1
        while v*t<=x:
            v*=t; k+=1
        assert v<=x<v*t
        return k, v==x
    
    def solve(a,b,m):
        aa=defaultdict(list); bb=defaultdict(list)
        for x in a: aa[x%m].append(x)
        for y in b: bb[y%m].append(y)
        allpairs=[]
        for r,arr in sorted(aa.items()):
            arr.sort(); bri=sorted(bb[r])
            assert len(bri)>=len(arr)
            for x,y in zip(arr,bri):
                assert y<=x and (x-y)%m==0
                allpairs.append((x,y))
        return allpairs
    
    def prefix(ai,bi,K):
        a=Counter(i+k for i,k in product(ai,K))
        b=Counter(i+k for i,k in product(bi,K))
        delta=0; visits=0
        for j in range(min(min(a),min(b)),max(max(a),max(b))+1):
            delta+=b[j]-a[j]
            assert delta>=0
            visits+=1
        return visits
    
    pairs=visits=width_big=0
    for m,h,R in ((3,1,99),(9,3,34)):
        t=F(128,125)**h
        assert 1<t and residue(t,m)==1
        g={}; i=0
        while True:
            r=2**i%m
            if r in g:
                break
            k,_=floor_log(2**i,t)
            rep=F(2**i)/t**k
            assert 1<=rep<t and residue(rep,m)==r
            g[r]=rep; i+=1
        # Both original generator residues must be in the actual finite subgroup.
        assert 2%m in g and 5%m in g and len(g)==m-m//3
        A=(2,5); B=(1,4,10)
        ai=[floor_log(F(x),t)[0] for x in A]
        bi=[k+1+int(not e) for k,e in (floor_log(F(y),t) for y in B)]
        for x,i in zip(A,ai):
            assert all(t**i<=x*g[r] for r in g)
        for y,j in zip(B,bi):
            assert all(y*g[r]<=t**j for r in g)
        K=list(range(R+1)); visits+=prefix(ai,bi,K)
        cat=[v*t**j for v,j in product(g.values(),K)]
        d=lcm(*(c.denominator for c in cat))
        assert d%3 and all((c*d).denominator==1 for c in cat)
        cc=[int(c*d) for c in cat]; width_big=max(width_big,max(cc).bit_length())
        pairs+=len(solve([x*c for x,c in product(A,cc)],[y*c for y,c in product(B,cc)],m))
    
    # Equal-count grid: D=(1-z)(1-2z+2z^2)=1-3z+4z^2-2z^3.
    # Strict g follows from positive middle quadratic; direct threshold at 1 fails.
    A=[1,1,1,3,3]
    B=[0,2,2,2,2]
    K=[]
    for i in range(9):
        from math import comb
        K += [i]*(comb(8,i)*2**i)
    visits+=prefix(A,B,K)
    # Small independent check after residue replication, with finite exact counts.
    p=3; h=2
    AK=Counter((k+i+j) for k,i,j in product(K,A,range(h)))
    BK=Counter((k+i+j) for k,i,j in product(K,B,range(h)))
    carry=[0]*h
    for i in range(max(max(AK),max(BK))+1):
        carry[i%h]+=BK[i]-AK[i]
        assert carry[i%h]>=0
    assert carry==[0]*h
    # A concrete multibase cut of the ordinary width-155 example.
    aa=[a*c for a,c in product((2,3),(1,2,3))]
    bb=[b*c for b,c in product((1,4,6,9),(1,2,3))]
    assert solve(aa,bb,5)==[(6,1),(6,6),(2,2),(3,3),(4,4),(9,9)]
    return {"virtual_exact_pairs":pairs,"prefix_visits":visits,"max_integral_cleared_width_bits":width_big,"pure_contact_moduli":[3,9],"ordinary_fixture_total":155}

def mixed_contact():
    # Width-234 positive-contact witness and width-240 false weak contact.
    # Shared contact at c=1 and exp(-beta)=2/3 for p=2.
    from collections import Counter
    from fractions import Fraction
    def valuation(n):
        k=0
        while n%2==0:
            k+=1
            n//=2
        return k
    def score(n):
        return Fraction(n)*Fraction(3,2)**valuation(n)
    out={}
    for m,u,v in ((3,16,3),(4,10,5)):
        A=(216,)+(6,)*m
        B=(9,)+(4,)*4+(8,)*u+(27,)*v
        assert sum(A)==sum(B)
        ma=min(map(score,A)); mb=min(map(score,B))
        assert ma==mb==9
        g=Counter(valuation(x) for x in B if score(x)==mb)
        g.subtract(valuation(x) for x in A if score(x)==ma)
        assert tuple(g[i] for i in range(3))==(1,-m,4)
        if m==4:
            assert sum(g[i]*Fraction(1,2)**i for i in range(3))==0
        else:
            c=[comb(5,i)*2**i for i in range(6)]
            gc=[sum(g[i]*c[j-i] for i in range(3) if 0<=j-i<len(c)) for j in range(8)]
            assert gc==[1,7,14,0,0,112,224,128]
            out["nonnegative_contact_coefficients"]=len(gc)
            out["contact_items_after_multiplier"]=sum(gc)
    return out

if __name__=="__main__":
    print(dumps({"valuation_and_native":valence_and_native(),
                 "unit_radix":unit_radix(),
                 "mixed_contact":mixed_contact()},sort_keys=True))
