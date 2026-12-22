#!/usr/bin/env python3
"""Replay matrix-valued signed cyclic correction over Z/3^b, with dense
matrix charge represented by direct products of fixed constants and data."""
from itertools import product,combinations
from random import Random
from math import comb,prod
from pathlib import Path
import json

def replay(D,b):
    n=3**b
    G=list(product(range(3),repeat=D))
    targets,inn,cols=3,4,5
    R=Random(2359+100*b+D)
    K={u:[R.randrange(n) for t,e in product(range(targets),range(inn))] for u in G}
    F={u:[R.randrange(n) for e,i in product(range(inn),range(cols))] for u in G}
    sz=targets*cols
    checks={}

    def apply_sep(F, J, coeff): # coefficient matrix output exponent row, input col
        F={a:v[:] for a,v in F.items()}
        for z in J:
            for a in list(F):
                if a[z]: continue
                addr=[a[:z]+(i,)+a[z+1:] for i in range(3)]
                sample=[F[c] for c in addr]
                for i,c in enumerate(addr):
                    F[c]=[sum(coeff(i,j)*v[l] for j,v in enumerate(sample))%n
                          for l in range(len(sample[0]))]
        return F

    sum3=lambda u,v:tuple((a+b)%3 for a,b in zip(u,v))
    def mv(A,B):
        return [sum(A[t*inn+e]*B[e*cols+i] for e in range(inn))%n
                for t,i in product(range(targets),range(cols))]
    direct={u:[0]*sz for u in G}
    for a,c in product(G,repeat=2):
        u=sum3(a,c); r=mv(K[a],F[c])
        direct[u]=[(x+y)%n for x,y in zip(direct[u],r)]

    forward=lambda i,j: comb(j,i)
    inverse=lambda i,j: (-1)**(j-i)*comb(j,i) if j>=i else 0
    A=apply_sep(K, range(D), forward)
    B=apply_sep(F, range(D), forward)
    assert apply_sep(A,range(D),inverse)==K and apply_sep(B,range(D),inverse)==F

    def ranked_multiset(Ka,Fb,D0):
        grid=tuple(product(range(3),repeat=D0))
        ranks=2*D0+1
        inv2=pow(2,-1,n)
        def transform(vec,width):
            w={a:[0]*(width*ranks) for a in grid}
            for a in grid:
                scal=2**a.count(2)
                for l,v in enumerate(vec[a]):
                    w[a][width*sum(a)+l]=scal*v%n
            return apply_sep(w,range(D0),comb)
        Ka=transform(Ka,targets*inn)
        Fb=transform(Fb,inn*cols)
        H={}
        for u in grid:
            C=[0]*(sz*ranks)
            for a in range(ranks):
                for b in range(ranks-a):
                    l=targets*inn
                    r=inn*cols
                    z=mv(Ka[u][l*a:l*(a+1)],Fb[u][r*b:r*(b+1)])
                    for i,v in enumerate(z):
                        C[(a+b)*sz+i]=(C[(a+b)*sz+i]+v)%n
            H[u]=C
        C=apply_sep(H,range(D0),lambda i,j:(-1)**(i-j)*comb(i,j) if i>=j else 0)
        return {u:[v*pow(inv2,u.count(2),n)%n for v in C[u][sz*sum(u):sz*(sum(u)+1)]] for u in grid}

    total={u:[0]*sz for u in G}
    by_j={}
    for s in range(min(b,D+1)):
        used=0
        for J in combinations(range(D),s):
            free=[i for i in range(D) if i not in J]
            GF=list(product(range(3),repeat=len(free)))
            expand=lambda j,freeu:tuple((dict(zip(J,j))|dict(zip(free,freeu)))[i] for i in range(D))
            for pairs in product(((1,2),(2,1),(2,2)),repeat=s):
                ja,jb=tuple(x for x,y in pairs),tuple(y for x,y in pairs)
                sliced=ranked_multiset({u:A[expand(ja,u)] for u in GF},
                                      {u:B[expand(jb,u)] for u in GF},len(free))
                for ex in product((1,2),repeat=s):
                    coeff=prod(((-3,-3) if x+y==3 else (9,6))[i-1]
                               for (x,y),i in zip(pairs,ex))
                    for f,v in sliced.items():
                        u=expand(ex,f)
                        total[u]=[(w+coeff*t)%n for w,t in zip(total[u],v)]
                used+=1
        by_j[s]=used
    C=apply_sep(total,range(D),inverse)
    assert C==direct
    return {"D":D,"modulus":n,"b":b,"matrix":[targets,inn,cols],
            "overflow_slices":by_j,"exact_output_coefficients":len(G)*sz}
out={"replays":[replay(D,b) for D,b in ((1,1),(2,2),(3,3),(4,2),(3,4),(1,5),(0,1))]}
Path(__file__).with_name("RR-WIDTH2-PRIMARY-CONVOLUTION-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
