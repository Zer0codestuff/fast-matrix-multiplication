from fractions import Fraction as F
from math import lcm, comb
import json

counts=dict(grid_intervals=0,grid_points=0,bank_entries=0,gram_cells=0,cleared_signs=0,degree_height=0)
# Conditional line-through-disk anti-concentration, exact integer lattice
# count; n is a square so the analytic bound is rational.
for n in [4,9,16]:
    k=int(n**0.5)
    for M in [16,32,64]:
        for ax,ay in [(F(1,k),0),(F(1,k),F(1,k)),(F(0),F(-1,k)),(F(3,5),F(4,5))]:
            assert ax*ax+ay*ay>=F(1,n)
            for bx,by in [(F(-1,4),F(-1,8)),(F(0),F(0)),(F(-1,2),F(1,8)),(F(1,8),F(-1,3))]:
                for r in [F(1,16),F(1,64),F(1,128)]:
                    inside=0
                    for j in range(M):
                        x=bx+ax*F(j,M);y=by+ay*F(j,M)
                        inside+=int(x*x+y*y<r*r);counts['grid_points']+=1
                    assert F(inside,M)<=2*r*k+F(1,M)
                    counts['grid_intervals']+=1
# Exact ordinary sparse integer power bank and fixed common denominator
# Gram. All columns use the original seed denominator rather than
# a product of denominators at each multiply.
for A in [[[2,1,0],[0,2,1],[0,0,-1]],[[1,0,-1],[0,3,0],[0,-1,2]],[[0,-2,0],[1,0,1],[0,0,3]]]:
    n=3;rowmax=max(sum(abs(a) for a in row) for row in A)
    for M in [16,64,256]:
        raw=[M-1,M//3,2]
        intbank=[raw];ratbank=[[F(v,M) for v in raw]]
        for j in range(1,13):
            intbank.append([sum(a*x for a,x in zip(row,intbank[-1])) for row in A])
            ratbank.append([sum(a*x for a,x in zip(row,ratbank[-1])) for row in A])
            assert all(F(x,M)==y for x,y in zip(intbank[-1],ratbank[-1]))
            assert max(abs(x) for x in intbank[-1])<=max(raw)*rowmax**j
            counts['degree_height']+=1;counts['bank_entries']+=n
        G=[[F(sum(a*b for a,b in zip(x,y)),M*M) for y in intbank] for x in intbank]
        for j in range(13):
            for k in range(13):
                assert G[j][k]==sum(a*b for a,b in zip(ratbank[j],ratbank[k]))
                counts['gram_cells']+=1
        # Exact rational squared norm of (A-wI)^m g, coefficient expansion
        # and positive common denominator clearing, evaluate at literal
        # rational points on the real slice.
        for m in [2,3,5]:
            P=[F(0)]*(2*m+1)
            for j in range(m+1):
                for k in range(m+1):
                    P[2*m-j-k]+=comb(m,j)*comb(m,k)*(-1)**(j+k)*G[j][k]
            for theta in [F(1,8),F(1,2),F(2),F(5,3)]:
                Q=P[:];Q[0]-=theta**(2*m)*G[0][0]
                den=lcm(*(q.denominator for q in Q));assert den>0
                intpoly=[int(den*q) for q in Q]
                for w in [F(-5,7),F(0),F(3,8),F(11,4)]:
                    v=sum(q*w**j for j,q in enumerate(Q))
                    vi=sum(q*w**j for j,q in enumerate(intpoly))
                    assert vi==den*v and (vi>0)==(v>0) and (vi==0)==(v==0)
                    direct=ratbank[0]
                    for _ in range(m):
                        direct=[sum(a*x for a,x in zip(row,direct))-w*direct[i] for i,row in enumerate(A)]
                    assert v==sum(x*x for x in direct)-theta**(2*m)*G[0][0]
                    counts['cleared_signs']+=1
print(json.dumps(counts,sort_keys=True))
