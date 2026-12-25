from fractions import Fraction as F
import random,json
rng=random.Random(257)
amgm=compact=ray=roots=moments=entries=0
def mat():
    x=F(rng.randint(1,12),rng.randint(1,12))
    u=F(rng.randint(-12,12),rng.randint(1,12))
    v=F(rng.randint(-12,12),rng.randint(1,12))
    y=(1+u*u+v*v)/x
    assert x*y-u*u-v*v==1
    return (x,y,u,v)
for d in range(2,11):
    for trial in range(70):
        # Around identity often; otherwise arbitrary exact Hermitian samples.
        if trial%3==0:
            ms=[(F(1),F(1)+F(trial%4,9),F(trial%3,3),F(0)) for _ in range(d)]
            ms=[(x,(1+u*u+v*v)/x,u,v) for x,y,u,v in ms]
        else:
            ms=[mat() for _ in range(d)]
        S=F(0)
        for i in range(d-1):
            x,y,*_=ms[i]; X,Y,*_=ms[i+1]
            a=x*Y*Y; b=y*X*X
            # Actual tensor diagonal indexed by all 8 bit triples.
            diag=[p*q*r for p in (x,y) for q in (X,Y) for r in (X,Y)]
            assert a==diag[3] and b==diag[4]
            entries+=2
            assert a*b==x*y*(X*Y)**2 >=1 and a+b>=2
            amgm+=1; S+=a+b
        x,y,*_=ms[-1]; S+=x+y
        assert x+y>=2 and len(ms)==d and S>=2*d
        if S<=4*d:
            B=F(4*d)
            for x,y,u,v in reversed(ms):
                assert 1/B<=min(x,y)<=max(x,y)<=B
                assert u*u+v*v==x*y-1<=B*B-1
                B=4*d*B*B
                compact+=1
for d in range(2,14):
    t=[2**(d-1-j) for j in range(d)]
    x=[F(2)**k for k in t]; y=[1/q for q in x]
    S=sum(x[j]*y[j+1]**2+y[j]*x[j+1]**2 for j in range(d-1))+x[-1]+y[-1]
    assert S==2*d+F(1,2)<4*d
    assert 4*t[0]**2>=3*sum(k*k for k in t)
    assert 2*sum(k*k for k in t)>=4**(d-1)
    assert 16*(d-1)+4==2*(8*(d-1)+2)
    ray+=1
for _ in range(900):
    blocks=[]
    for j in range(rng.randint(1,8)):
        n=rng.randint(2,12); v=[F(rng.randint(-30,30),7) for _ in range(n)]
        avg=sum(v)/n; blocks.append([x-avg for x in v])
    N=sum(map(len,blocks)); delta=max(max(v)-min(v) for v in blocks)
    assert all(sum(v)==0 for v in blocks)
    assert 4*sum(x*x for v in blocks for x in v)<=N*delta*delta
    roots+=1
for _ in range(1000):
    a=[F(rng.randint(-100,100),13) for _ in range(rng.randint(2,16))]
    w=[rng.randint(1,100) for _ in a]; w=[F(k,sum(w)) for k in w]
    mean=sum(x*p for x,p in zip(a,w))
    v=sum(p*(x-mean)**2 for p,x in zip(w,a))
    t=sum(p*(x-mean)**3 for p,x in zip(w,a))
    assert abs(t)<=2*max(map(abs,a))*v
    moments+=1
print(json.dumps(dict(adjacent_amgm=amgm,actual_tensor_entries=entries,compact_factor_bounds=compact,dyadic_exponential_rays=ray,tracezero_range=roots,centered_third_moments=moments),sort_keys=True,indent=2))
