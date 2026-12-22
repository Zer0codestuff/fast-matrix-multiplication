from fractions import Fraction as F
from itertools import product,combinations
from random import Random
from math import factorial,lcm
from pathlib import Path
import sys,json
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f295-replay'))
from check_strassen_valuation import base,roots,vv

def mul(a,b,radicals):
    c=[F(0)]*8
    for i,ai in enumerate(a):
        if not ai:continue
        for j,bj in enumerate(b):
            if not bj:continue
            u=ai*bj;r=i&j
            for k,v in enumerate(radicals):
                if r>>k&1:u*=v
            c[i^j]+=u
    return c

def denom_and_bound():
    bank=base(F(127,121),F(61,68))
    weights={}
    J=1
    for a,b,w in bank:
        q=sum(x*x for x in a)*sum(x*x for x in b)
        weights[q]=weights.get(q,F(0))+sum(map(abs,w))/4
        J=lcm(J,*(q.denominator*x.denominator for x in w))
    J*=4
    assert len(weights)==3 and J==8256184349257115392
    radicals=list(weights)
    vec=[F(1)]+[F(0)]*7
    mb=[]
    for signs in product([-1,1],repeat=3):
        m=[F(0)]*8
        lo=hi=F(0)
        for k,r in enumerate(radicals):
            m[1<<k]=J*weights[r]*signs[k]
            assert m[1<<k].denominator==1
            rlo,rhi=roots(r)
            if signs[k]<0:rlo,rhi=-rhi,-rlo
            lo+=weights[r]*rlo
            hi+=weights[r]*rhi
        assert lo*hi>0 and max(abs(lo),abs(hi))<5
        mb.append((lo,hi))
        vec=mul(vec,m,radicals)
    assert all(c==0 for c in vec[1:])
    a=abs(vec[0]); H=23*J*(5*J)**7
    assert a.denominator==1 and 0<a<=H
    return int(a),H

def det(m):
    m=[list(x) for x in m];N=len(m);x=F(1)
    for i in range(N):
        j=next((k for k in range(i,N) if m[k][i]),None)
        if j is None:return F(0)
        if j!=i:m[j],m[i]=m[i],m[j];x=-x
        p=m[i][i];x*=p
        for k in range(i+1,N):
            f=m[k][i]/p
            m[k]=[a-f*b for a,b in zip(m[k],m[i])]
    return x

def level(i,q,rng):
    a=[[F(x,15) for x in row] for row in [[12,8],[6,6],[4,8],[8,8]]]
    assert sum(map(sum,a))==4 and max(map(max,a))<1
    g=[rng.randrange(4) for _ in range(q)]
    f=[[rng.randrange(q) for _ in range(2)] for _ in range(q)]
    c=[[[F(0) for _ in range(q)] for _ in range(q)] for _ in range(4)]
    for x,s,t in product(range(4),range(q),range(2)):
        c[x][s][f[s][t]]+=a[x^g[s]][t]
    assert all(vv(v)>=1 for x in c for row in x for v in row)
    return c

def col(w,A,q):
    b=[F(1)]*q
    for i,x in reversed(list(enumerate(w))):
        b=[sum(a*v for a,v in zip(row,b)) for row in A[i][x]]
    return b

def fixtures():
    rng=Random(296);found=checks=0
    for q in (2,3,4):
        for r in range(9):
            A=[level(l,q,rng) for l in range(16)]
            words=[()]+[(x,) for x in range(4)]+list(product(range(4),repeat=2))
            early=[(len(w),col(w,A,q)) for w in words]
            pick=next((b for b in combinations(early,q) if det([v for _,v in b])),None)
            if pick is None:continue
            es,bs=zip(*pick)
            M=[[v*15**e for v in b] for e,b in pick]
            assert all(x.denominator==1 for row in M for x in row)
            d=det(M)
            assert d.denominator==1 and vv(d)<16
            for r in range(4):
                L=1+int(vv(d))
                w=[(r+3*i)%4 for i in range(L)]
                v=col(w,A,q)
                assert all(vv(vv0)>=L for vv0 in v)
                ms=[det(M[:i]+[[x*15**L for x in v]]+M[i+1:]) for i in range(q)]
                cs=[mi*F(15)**(e-L)/d for e,mi in zip(es,ms)]
                for s in range(q):
                    assert sum(c*b[s] for c,b in zip(cs,bs))==v[s]
                E=15**L*d-sum(15**e*mi for e,mi in zip(es,ms))
                assert E and E.denominator==1 and vv(1-sum(cs))==0
                assert (1-sum(cs))*15**L*d==E
                checks+=1
            found+=1
    assert found>=20
    return found,checks

def main():
    D,H=denom_and_bound()
    c,b=fixtures()
    qtests={}
    for q in range(1,5):
        times=[0]
        for j in range(q):
            times.append(1+8*((factorial(q)-1).bit_length()+q*times[-1]*(H-1).bit_length()))
        qtests[str(q)]=times
    print(json.dumps(dict(status='PASS',normalization_D=D,archimedean_height_H=H,
                          H_bits=H.bit_length(),toy_changing_windows=c,Cramer_exact_checks=b,
                          window_bound_recurrences=qtests),indent=2))
if __name__=='__main__':main()
