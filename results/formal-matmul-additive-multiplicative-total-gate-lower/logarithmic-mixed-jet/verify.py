import itertools,json,random
class Field:
    def __init__(self,p,poly=0): self.p=p;self.poly=poly;self.q=(1<<(poly.bit_length()-1)) if poly else p
    def add(self,x,y): return x^y if self.poly else (x+y)%self.p
    def neg(self,x): return x if self.poly else (-x)%self.p
    def sub(self,x,y): return self.add(x,self.neg(y))
    def mul(self,x,y):
        if not self.poly:return x*y%self.p
        z=0
        while y:
            if y&1:z^=x
            y>>=1;x<<=1
            if x&self.q:x^=self.poly
        return z
    def inv(self,x):
        assert x
        if not self.poly:return pow(x,-1,self.p)
        return next(y for y in range(1,self.q) if self.mul(x,y)==1)
    def div(self,x,y):return self.mul(x,self.inv(y))
    def sv(self,a,t):return [self.mul(x,t) for x in a]
    def av(self,a,b):return [self.add(x,y) for x,y in zip(a,b)]
    def ov(self,a,b):return [self.mul(x,y) for x in a for y in b]
    def sum(self,a):
        z=0
        for x in a:z=self.add(z,x)
        return z
    def dot(self,a,b):return self.sum(self.mul(x,y) for x,y in zip(a,b))
    def product(self,a,b):return tuple(self.sum(self.mul(a[i],b[j]) for i,j in itertools.product(range(4),repeat=2) if i&j==0 and i|j==k) for k in range(4))
    def inverse(self,a):
        t=self.inv(a[0]);y=self.neg(self.mul(a[1],self.mul(t,t)));z=self.neg(self.mul(a[2],self.mul(t,t)));w=self.neg(self.mul(t,self.sum([self.mul(a[1],z),self.mul(a[2],y),self.mul(a[3],t)])))
        b=(t,y,z,w);assert self.product(a,b)==(1,0,0,0);return b
class Test:
    def __init__(self,F,x,u,v):
        self.F=F;self.d=len(x);self.u=u;self.v=v;self.R=[];self.J=[];self.K=[];self.sources=[];self.coeffs=[];self.adds=0;self.muls=0
        for i,k in enumerate(x):
            g=[int(i==j) for j in range(self.d)]
            h=[0]*(self.d*self.d)
            lam=F.sv(g,F.inv(k))
            z=F.sv(F.ov(lam,lam),F.neg(1))
            self.R.append((k,g,h,lam));self.K.append(z)
            self.J.append((k,u[i],v[i],0));self.coeffs.append({i:1});self.sources.append(z)
    def constant(self,c):
        assert c
        d=self.d
        self.R.append((c,[0]*d,[0]*(d*d),[0]*d));self.K.append([0]*(d*d));self.J.append((c,0,0,0));self.coeffs.append({});return len(self.R)-1
    def trygate(self,op,i,j):
        F=self.F;d=self.d
        a,A,H,L=self.R[i];b,B,G,P=self.R[j]
        if op in '+-':
            sign=1 if op=='+' else F.neg(1)
            z=F.add(a,F.mul(sign,b))
            if not z:return None
            g=F.av(A,F.sv(B,sign));h=F.av(H,F.sv(G,sign))
            c1=F.div(a,z);c2=F.div(F.mul(sign,b),z)
            delta=F.av(L,F.sv(P,F.neg(1)))
            fresh=F.sv(F.ov(delta,delta),F.mul(c1,c2))
            assert all(F.mul(fresh[i*d+j],fresh[k*d+l])==F.mul(fresh[i*d+l],fresh[k*d+j]) for i,j,k,l in itertools.product(range(d),repeat=4))
            J=tuple(F.add(x,F.mul(sign,y)) for x,y in zip(self.J[i],self.J[j]))
            self.adds+=1
        elif op=='*':
            z=F.mul(a,b);g=F.av(F.sv(A,b),F.sv(B,a));h=F.av(F.av(F.sv(H,b),F.sv(G,a)),F.av(F.ov(A,B),F.ov(B,A)))
            c1=c2=1;fresh=[0]*(d*d);J=F.product(self.J[i],self.J[j]);self.muls+=1
        else:
            den=F.inv(b);z=F.mul(a,den)
            g=F.sv(F.av(A,F.sv(B,F.neg(z))),den)
            h=F.sv(F.av(F.av(H,F.sv(G,F.neg(z))),F.sv(F.av(F.ov(g,B),F.ov(B,g)),F.neg(1))),den)
            c1=1;c2=F.neg(1);fresh=[0]*(d*d);J=F.product(self.J[i],F.inverse(self.J[j]));self.muls+=1
        lam=F.sv(g,F.inv(z))
        direct=F.av(F.sv(h,F.inv(z)),F.sv(F.ov(lam,lam),F.neg(1)))
        k=F.av(F.av(F.sv(self.K[i],c1),F.sv(self.K[j],c2)),fresh);assert direct==k
        c={}
        for q,v in self.coeffs[i].items(): c[q]=F.add(c.get(q,0),F.mul(c1,v))
        for q,v in self.coeffs[j].items(): c[q]=F.add(c.get(q,0),F.mul(c2,v))
        if any(fresh):c[len(self.sources)]=1;self.sources.append(fresh)
        got=[0]*(d*d)
        for q,v in c.items():got=F.av(got,F.sv(self.sources[q],v))
        assert got==k and len(self.sources)<=d+self.adds
        assert (z,F.dot(g,self.u),F.dot(g,self.v),F.dot(h,F.ov(self.u,self.v)))==J
        assert F.av(F.sv(got,z),F.sv(F.ov(lam,lam),z))==h
        self.R.append((z,g,h,lam));self.K.append(k);self.coeffs.append(c);self.J.append(J)
        return len(self.R)-1
    def gate(self,op,i,j):
        k=self.trygate(op,i,j)
        if k is None:raise ValueError("chart point zero")
        return k
def run():
    r=random.Random(14412026);out={}
    for F in (Field(2,7),Field(2,11),Field(3),Field(5),Field(101)):
        adds=muls=outputs=0;zero_reject=0
        for d in (2,4,6):
            for _ in range(14):
                e=Test(F,[r.randrange(1,F.q) for _ in range(d)],[r.randrange(F.q) for _ in range(d)],[r.randrange(F.q) for _ in range(d)])
                e.constant(1)
                for _ in range(26):
                    i,j=r.randrange(len(e.R)),r.randrange(len(e.R));op=r.choice('+-*/')
                    k=e.trygate(op,i,j)
                    if k is None:zero_reject+=1
                adds+=e.adds;muls+=e.muls
        for a,b in ((1,2),(2,2),(2,3),(3,2)):
            d=2*a*b;ncomplete=0;tries=0
            while ncomplete<5:
                tries+=1;assert tries<5000
                x=[r.randrange(1,F.q) for _ in range(d)]
                e=Test(F,x,[r.randrange(F.q) for _ in range(d)],[r.randrange(F.q) for _ in range(d)])
                A=lambda i,j:i*b+j
                B=lambda j,k:a*b+j*a+k
                try:
                    for i,k in itertools.product(range(a),repeat=2):
                        v=e.gate('*',A(i,0),B(0,k))
                        # Variable rational cancellation, no extra log-Hessian source.
                        v=e.gate('/',e.gate('*',v,A(0,0)),A(0,0))
                        for j in range(1,b):
                            v=e.gate('+',v,e.gate('*',A(i,j),B(j,k)))
                        H=[0]*(d*d)
                        for j in range(b):
                            q,z=A(i,j),B(j,k);H[q*d+z]=H[z*d+q]=1
                        assert e.R[v][2]==H
                    ncomplete+=1;outputs+=a*a
                except ValueError:zero_reject+=1
                adds+=e.adds;muls+=e.muls
        assert adds>0 and muls>0 and outputs>0
        out['GF'+str(F.q)]={'nonzero_additive_checks':adds,'multiplicative_division_checks':muls,'literal_product_hessians':outputs,'explicit_zero_chart_rejections':zero_reject}
    return out
if __name__=='__main__':print(json.dumps(run(),sort_keys=True))
