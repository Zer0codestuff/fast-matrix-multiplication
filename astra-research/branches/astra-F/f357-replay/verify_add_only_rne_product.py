from fractions import Fraction as Q
from pathlib import Path
import random,json

def pow2(k):
    return Q(2**k)if k>=0 else Q(1,2**(-k))

class FP:
    def __init__(self,p):
        self.p=p;self.N=0;self.C=Q(2**(p-1));self.h=p-1
    def rnd(self,x):
        self.N+=1
        if not x:return Q(0)
        if x<0:return -self.rnd(-x)
        k=x.numerator.bit_length()-x.denominator.bit_length()
        if x<pow2(k):k-=1
        delta=pow2(k-self.p+1)
        v=x/delta;n=v.numerator//v.denominator;r=v-n
        if r>Q(1,2)or r==Q(1,2) and n%2:n+=1
        return n*delta
    def add(self,x,y):return self.rnd(x+y)
    def sub(self,x,y):return self.rnd(x-y)
    def shift(self,x,k):return self.rnd(x*pow2(k))
    def ri(self,z):
        assert 0<=z<=2**(self.p-2)
        return self.sub(self.add(self.C,z),self.C)
    def and_(self,a,b):return self.ri(self.shift(self.add(a,b),-1))
    def xor(self,a,b):return self.sub(self.add(a,b),self.shift(self.and_(a,b),1))
    def bit(self,N):
        Z=self.ri(self.shift(N,-1))
        r=self.sub(N,self.shift(Z,1))
        assert r in (-1,0,1)
        p=self.ri(self.shift(self.add(Q(1),r),-1))
        m=self.ri(self.shift(self.sub(Q(1),r),-1))
        return self.sub(Z,m),self.add(p,m)
    def bits(self,N):
        out=[]
        for _ in range(self.h):
            N,z=self.bit(N);out.append(z)
        assert not N
        return out
    def school(self,N,M):
        X,Y=self.bits(N),self.bits(M)
        U=[Q(0)]*(2*self.h)
        for i,b in enumerate(Y):
            row=[Q(0)]*i+[self.and_(a,b)for a in X]+[Q(0)]*(self.h-i)
            c=Q(0)
            for k,(a,x)in enumerate(zip(U,row)):
                s=self.xor(a,x)
                b0=self.and_(a,x);b1=self.and_(s,c)
                U[k]=self.xor(s,c)
                c=self.add(b0,b1) # b0 and b1 cannot both be 1
            assert not c
        # The following reconstruction in this machine is never Y*N.
        return U
    def code(self,x):
        v=self.rnd(x)
        return self.ri(self.shift(self.add(Q(1),v),self.p-3))
    def mul_grid(self,x,y):
        N,M=self.code(x),self.code(y)
        ys=self.school(N,M)
        k=self.p-3;r0=Q(0);direct=Q(0)
        for i in range(len(ys)-1,k-1,-1):
            z=self.shift(ys[i],i-2*k)
            r0=self.add(r0,z);direct+=z
        assert r0==direct
        got=self.add(self.sub(self.sub(r0,self.shift(N,-k)),self.shift(M,-k)),Q(1))
        # Replay comparison, not part of the simulated circuit.
        assert abs(r0-N*M*pow2(-2*k))<pow2(-k)
        return got

rr=random.Random(31017)
rows=[]
for p,nruns in ((5,80),(6,60),(9,35),(13,20),(25,10),(53,4)):
    F=FP(p);u=pow2(-p)
    for a,b in [(0,0),(1,0),(0,1),(1,1)]:
        assert F.and_(Q(a),Q(b))==a*b and F.xor(Q(a),Q(b))==(a^b)
    for i in range(min(128,2**(p-2)+1)):
        k,z=F.bit(Q(i));assert k==i//2 and z==i%2
    inputs=[(Q(rr.randrange(-1000,1001),1000),Q(rr.randrange(-1000,1001),1000))for _ in range(nruns)]
    inputs +=[(Q(x),Q(y))for x in (-1,0,1)for y in (-1,0,1)]
    worst=Q(0);start=F.N
    for x,y in inputs:
        z=F.mul_grid(x,y)
        worst=max(worst,abs(z-x*y)/u)
    assert worst<40
    rows.append(dict(p=p,cases=len(inputs),worst_error_over_u=float(worst),roundings=F.N-start,paired_products=0))
ans=dict(status='PASS',cases=sum(z['cases']for z in rows),rows=rows)
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps(ans))
