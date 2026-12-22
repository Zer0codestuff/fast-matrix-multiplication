"""Finite exact interpolation and forbidden-pole fixtures, not a path census."""
from random import Random
import json
rng=Random(704)
out=[]
for p in (2,3,5,7,11,101):
    fits=0;excluded=0;actual=0
    for _ in range(120):
        n=4;m=3;l=2
        w=[1]+[rng.randrange(p) for _ in range(m-1)]
        z=[rng.randrange(p) for _ in range(n)]
        z[-1]=1
        u=[1,0,0,0];v=[1,rng.randrange(p)]
        a=rng.randrange(p);b=(a+z[0])%p
        X0=[[a*w[i]%p]+[rng.randrange(p) for j in range(n-1)] for i in range(m)]
        DX=[[wi*zj%p for zj in z] for wi in w]
        DY=[[ui*vj%p for vj in v] for ui in u]
        Y0=[[rng.randrange(p) for j in range(l)] for i in range(n-1)]
        Y0.append([(-b*v[j]-sum(z[i]*Y0[i][j] for i in range(n-1)))%p for j in range(l)])
        add=lambda A,D,t:[[ (a+t*d)%p for a,d in zip(aa,dd)] for aa,dd in zip(A,D)]
        mul=lambda A,B:[[sum(a*b for a,b in zip(row,col))%p for col in zip(*B)] for row in A]
        Z=mul(X0,Y0)
        assert mul(add(X0,DX,1),add(Y0,DY,1))==Z
        vals=[]
        for t in range(p):
            d=((1-t)*b+t*a)%p
            Y=add(Y0,DY,t)
            if not d and (a or b):
                excluded+=1
                if t not in (0,1):
                    assert all(mul(add(X0,DX,lam),Y)!=Z for lam in range(p))
                    actual+=1
                continue
            lam=(t*a*pow(d,-1,p))%p if d else 0
            assert mul(add(X0,DX,lam),Y)==Z
            fits+=1
            vals.append(t)
        if p>3:assert any(t not in (0,1) for t in vals)
    for x in range(p):
        valid=True
        for a in range(2,p):
            valid&=any((x-a)*w%p==1 for w in range(p))
        assert valid==(x<2)
    out.append(dict(K=p,linear_interpolation_checks=fits,uncertified_poles=excluded,
                    actual_interior_poles=actual,inverse_rows_sharp=p-2))
print(json.dumps(out,indent=2))
