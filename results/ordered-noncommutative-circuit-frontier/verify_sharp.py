#!/usr/bin/env python3
"""Exact finite structural controls; no numerical rank or asymptotic assertions."""
import json
from itertools import product
from math import factorial
from fractions import Fraction as Q
import crossing

def oriented(F,a,b,o,i,j,k,l):
    L,R,r=crossing.factors(F,a,b,o)
    left,right=((i,l),(j,k)) if o else ((i,k),(j,l))
    return sum(x*y for x,y in zip(L[left],R[right]))

def pivot_reader(L,a,b,r):
    # Dense integral shear charts on the two physical factors.
    P=[[int(i==j)+int(j==i+1) for j in range(a)] for i in range(a)]
    V=[[int(i==j)-int(i==j+1) for j in range(b)] for i in range(b)]
    Pi=crossing.inv(P); Vi=crossing.inv(V)
    # F(i,l,s)=sum_(u,v) P(i,u) V(l,v) H(s,u,v).
    H={(u,v,s):sum(Pi[u][i]*Vi[v][l]*L[i,l][s]
                   for i in range(a) for l in range(b))
       for u,v,s in product(range(a),range(b),range(r))}
    return P,V,H

def four():
    checks=off=words=wordchecks=wrap=0
    for a,b in [(2,2),(2,3),(3,2),(3,4)]:
        Fs=crossing.crossing(a,b)
        total={(i,j,k,l):0 for i,j,k,l in product(range(a),range(a),range(b),range(b))}
        for e,F in enumerate(Fs):
            o=e%2
            L,R,r=crossing.factors(F,a,b,o)
            P,V,H=pivot_reader(L,a,b,r)
            for i,j,k,l in total:
                if o:
                    # Apply H^T to already-computed inner bilinear readers.
                    coeff=sum(P[i][u]*V[l][v]*sum(H[u,v,s]*R[j,k][s] for s in range(r))
                              for u,v in product(range(a),range(b)))
                    wrap+=1
                else:
                    coeff=sum(L[i,k][s]*R[j,l][s] for s in range(r))
                assert coeff==F.get((i,j,k,l),0)
                total[i,j,k,l]+=coeff; checks+=1
                off+=bool(coeff and not (i==j and k==l))
        assert all(v==int(i==j and k==l) for (i,j,k,l),v in total.items())
    # An entire two-digit coefficient word must use ONE common orientation.
    a=b=2
    Fs=crossing.crossing(a,b); D=list(product(range(a),range(a),range(b),range(b)))
    totals={(z,z2):0 for z,z2 in product(D,repeat=2)}
    for t,(F,G) in enumerate(product(Fs,repeat=2)):
        o=t%2; words+=1
        L,R,r=crossing.factors(F,a,b,o)
        L2,R2,r2=crossing.factors(G,a,b,o)
        for z,z2 in totals:
            i,j,k,l=z; ii,jj,kk,ll=z2
            lf,rf=((i,l),(j,k)) if o else ((i,k),(j,l))
            lg,rg=((ii,ll),(jj,kk)) if o else ((ii,kk),(jj,ll))
            val=sum(L[lf][s]*L2[lg][t]*R[rf][s]*R2[rg][t]
                    for s,t in product(range(r),range(r2)))
            assert val==F.get(z,0)*G.get(z2,0)
            totals[z,z2]+=val;wordchecks+=1
    assert all(v==int(i==j and k==l and ii==jj and kk==ll)
               for ((i,j,k,l),(ii,jj,kk,ll)),v in totals.items())
    return dict(piece_checks=checks,wrapping_checks=wrap,off_support_terms=off,
                common_words=words,two_digit_checks=wordchecks)

def six():
    checks=off=rotations=inner_checks=0
    for a,b,c in [(2,2,2),(2,3,2),(3,2,2)]:
        Fs=crossing.crossing(a,c)
        Z=list(product(range(a),range(b),range(c),range(a),range(b),range(c)))
        total={z:0 for z in Z}
        for e,F in enumerate(Fs):
            o=e%2
            L,R,r=crossing.factors(F,a,c,o)
            if o:
                # The rotated polynomial on B, CA', B', C'A uses
                # an independent exact rectangular four-letter crossing.
                Gs=crossing.crossing(b,r)
                G={(j,J,s,S):0 for j,J,s,S in product(range(b),range(b),range(r),range(r))}
                for k,gg in enumerate(Gs):
                    m=k%2
                    L0,R0,r0=crossing.factors(gg,b,r,m)
                    for key in G:
                        j,J,s,S=key
                        x,y=((j,S),(J,s)) if m else ((j,s),(J,S))
                        v=sum(L0[x][u]*R0[y][u] for u in range(r0))
                        assert v==gg.get(key,0);G[key]+=v;inner_checks+=1
                assert all(v==int(j==J and s==S) for (j,J,s,S),v in G.items())
            for z in Z:
                i,j,k,I,J,K=z
                if o:
                    # Scalar coefficients of the rotated word, then exact
                    # cyclic restoration: tuple (j,k,I,J,K,i) -> z.
                    val=sum(R[I,k][s]*L[i,K][S]*G[j,J,s,S]
                            for s,S in product(range(r),repeat=2))
                    rotated=z[1:]+z[:1]
                    assert rotated[-1:]+rotated[:-1]==z;rotations+=1
                else:
                    # Trilinear grouped input on (a_i b_j), c_k;
                    # decoder slot (s,j). Same independent right side.
                    val=sum(L[i,k][s]*int(j==h)*R[I,K][s]*int(J==h)
                            for s,h in product(range(r),range(b)))
                assert val==F.get((i,I,k,K),0)*int(j==J)
                total[z]+=val;checks+=1
                off+=bool(val and not (i==I and j==J and k==K))
        assert all(v==int(i==I and j==J and k==K) for (i,j,k,I,J,K),v in total.items())
    return dict(ordered_coefficients=checks,off_support_terms=off,cyclic_reconstructions=rotations,
                inner_quartic_coefficients=inner_checks)

def parts(d):
    def rec(p):
        if len(p)==d:
            yield p;return
        for i in range(max(p,default=-1)+2):
            yield from rec(p+(i,))
    return tuple(rec(()))

def fine(p,q):
    # Each block of p lies inside a block of q.
    return all(p[i]!=p[j] or q[i]==q[j] for i,j in product(range(len(p)),repeat=2))

def mu(p,q):
    if not fine(p,q): return 0
    ans=1
    for j in set(q):
        k=len({p[i] for i in range(len(p)) if q[i]==j})
        ans*=(-1)**(k-1)*factorial(k-1)
    return ans

def canon(p):
    D={}
    return ''.join(chr(65+D.setdefault(x,len(D))) for x in p)

def patterns():
    census=[];mob=0;perm=0
    for d in range(1,7):
        P=parts(d); census.append(len(P))
        for p,q in product(P,repeat=2):
            assert sum(mu(p,r) for r in P if fine(r,q))==int(p==q);mob+=1
        # Coefficients of exact all-distinct row-ordered permanent.
        z=tuple(range(d))
        for q in P:
            assert sum(mu(z,r) for r in P if fine(r,q))==int(z==q);perm+=1
    assert mu(tuple(range(4)),(0,1,0,1))==1
    hard=[canon(p) for p in parts(6) if len(set(p))==3 and all(p.count(x)==2 for x in set(p))
          and all(x!=y for x,y in zip(p,p[1:]))]
    assert set(hard)==set(['ABACBC','ABCABC','ABCACB','ABCBAC','ABCBCA'])
    s='ABACBC'
    assert {canon(t[i:]+t[:i]) for t in (s,s[::-1]) for i in range(6)}=={'ABACBC','ABCACB','ABCBAC'}
    return dict(partition_counts=census,mobius_checks=mob,permanent_checks=perm,
                reduced_three_pair_patterns=sorted(hard))

def geometry():
    x,y,C=Q(93,100),Q(1771,1000),Q(51,25)
    a,b,c=Q(1),Q(2),1+x
    D=(a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c)
    assert b*b<a*a+c*c and D>0
    margin=C*C*D-4*a*a*b*b*c*c
    assert margin>0 and y*y+x*x>4 and C*C>1+y*y and y*y>2
    return dict(reader_margin=str(margin),threshold_margin=str(y*y+x*x-4),
                crossing_margin=str(C*C-1-y*y))

print(json.dumps(dict(four=four(),six=six(),patterns=patterns(),geometry=geometry()),sort_keys=True,indent=2))

