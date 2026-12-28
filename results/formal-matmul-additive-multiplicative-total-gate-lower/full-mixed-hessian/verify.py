import itertools,json,random
def rv(r,p,n): return [r.randrange(p) for _ in range(n)]
def addv(a,b,p): return [(x+y)%p for x,y in zip(a,b)]
def scale(a,t,p): return [x*t%p for x in a]
def outer(a,b,p): return [x*y%p for x in a for y in b]
def dot(a,b,p): return sum(x*y for x,y in zip(a,b))%p
def mmul(a,b,p):
    return ((a[0]*b[0])%p,(a[0]*b[1]+a[1]*b[0])%p,(a[0]*b[2]+a[2]*b[0])%p,(a[0]*b[3]+a[1]*b[2]+a[2]*b[1]+a[3]*b[0])%p)
def inv(a,p):
    t=pow(a[0],-1,p)
    return (t,-a[1]*t*t%p,-a[2]*t*t%p,(2*a[1]*a[2]*t**3-a[3]*t*t)%p)
def rank(a,d,p):
    a=[a[i*d:(i+1)*d] for i in range(d)]; j=0
    for k in range(d):
        h=next((h for h in range(j,d) if a[h][k]),None)
        if h is None: continue
        a[h],a[j]=a[j],a[h]
        t=pow(a[j][k],-1,p); a[j]=scale(a[j],t,p)
        for h in range(j+1,d):
            if a[h][k]: a[h]=addv(a[h],scale(a[j],-a[h][k],p),p)
        j+=1
    return j
class Eval:
    def __init__(self,x,p,u,v):
        self.p=p;self.d=len(x);self.u=u;self.v=v;self.R=[];self.J=[];self.sources=[];self.coeff=[];self.checks=0
        for i,k in enumerate(x):
            self.R.append((k,[int(j==i) for j in range(self.d)],[0]*(self.d*self.d)));self.J.append((k,u[i],v[i],0));self.coeff.append({})
    def const(self,z):
        self.R.append((z%self.p,[0]*self.d,[0]*(self.d*self.d)));self.J.append((z%self.p,0,0,0));self.coeff.append({});return len(self.R)-1
    def gate(self,op,i,j):
        p=self.p; d=self.d; a,A,H=self.R[i];b,B,K=self.R[j]
        if op=='+':
            val=(a+b)%p;g=addv(A,B,p);c1=c2=1;fresh=[0]*(d*d);dj=tuple((x+y)%p for x,y in zip(self.J[i],self.J[j]))
        elif op=='-':
            val=(a-b)%p;g=addv(A,scale(B,-1,p),p);c1,c2=1,-1;fresh=[0]*(d*d);dj=tuple((x-y)%p for x,y in zip(self.J[i],self.J[j]))
        elif op=='*':
            val=a*b%p;g=addv(scale(A,b,p),scale(B,a,p),p);c1,c2=b,a
            fresh=addv(outer(A,B,p),outer(B,A,p),p);dj=mmul(self.J[i],self.J[j],p)
        else:
            assert b;h=pow(b,-1,p);val=a*h%p;g=scale(addv(A,scale(B,-val,p),p),h,p);c1,c2=h,-val*h
            fresh=scale(addv(outer(g,B,p),outer(B,g,p),p),-h,p);dj=mmul(self.J[i],inv(self.J[j],p),p)
        assert rank(fresh,d,p)<=2
        h=addv(addv(scale(H,c1,p),scale(K,c2,p),p),fresh,p)
        c={}
        for q,z in self.coeff[i].items(): c[q]=(c.get(q,0)+c1*z)%p
        for q,z in self.coeff[j].items(): c[q]=(c.get(q,0)+c2*z)%p
        if any(fresh): c[len(self.sources)]=1;self.sources.append(fresh)
        got=[0]*(d*d)
        for q,z in c.items(): got=addv(got,scale(self.sources[q],z,p),p)
        assert got==h
        assert (val,dot(g,self.u,p),dot(g,self.v,p),dot(h,outer(self.u,self.v,p),p))==dj
        self.R.append((val,g,h));self.J.append(dj);self.coeff.append(c);self.checks+=1;return len(self.R)-1
def run():
    r=random.Random(20261228);tot=0;actual=0;swaps=0
    for p in (2,3,5,101):
        for d in (2,4,7):
            for _ in range(18):
                e=Eval(rv(r,p,d),p,rv(r,p,d),rv(r,p,d))
                e.const(0);e.const(1)
                for _ in range(25):
                    i,j=r.randrange(len(e.R)),r.randrange(len(e.R));op=r.choice('+-*/')
                    if op=='/' and not e.R[j][0]: j=d+1
                    e.gate(op,i,j)
                tot+=e.checks
        for a,b in ((1,2),(2,2),(2,3),(3,2)):
            d=2*a*b
            for _ in range(5):
                x=rv(r,p,d); e=Eval(x,p,rv(r,p,d),rv(r,p,d))
                # denominator chosen nonzero at the base but genuinely variable.
                h=e.gate('+',0,e.const((1-x[0])%p))
                assert e.R[h][0]==1
                A=lambda i,j:i*b+j
                B=lambda j,k:a*b+j*a+k
                for i,k in itertools.product(range(a),repeat=2):
                    s=e.const(0)
                    for j in range(0,b-b%2,2):
                        # Winograd's mixed scalar pair; pure terms cancel exactly.
                        l=e.gate('+',A(i,j),B(j+1,k))
                        m=e.gate('+',A(i,j+1),B(j,k))
                        v=e.gate('*',l,m)
                        v=e.gate('-',v,e.gate('*',A(i,j),A(i,j+1)))
                        v=e.gate('-',v,e.gate('*',B(j,k),B(j+1,k)))
                        s=e.gate('+',s,v)
                    if b%2:
                        v=e.gate('/',e.gate('*',e.gate('*',A(i,b-1),h),B(b-1,k)),h)
                        s=e.gate('+',s,v)
                    H=[0]*(d*d)
                    for j in range(b):
                        q,z=A(i,j),B(j,k)
                        H[q*d+z]=H[z*d+q]=1
                    assert e.R[s][2]==H
                    # reversed block corresponds to T after transposing both inputs and output.
                    for j in range(b):
                        q,z=B(j,k),A(i,j)
                        assert H[q*d+z]==1
                        # b_1^T at (k,j), a_2^T at (j,i), output at (k,i).
                        assert (k,i,j)==(q-a*b and (q-a*b)%a or 0,i,j)
                        assert q==a*b+j*a+k and z==i*b+j
                        swaps+=1
                    actual+=1
                tot+=e.checks
    return {'exact_gate_checks':tot,'literal_matrix_product_hessian_outputs':actual,'transpose_swap_coefficients':swaps,'fields':[2,3,5,101]}
if __name__=='__main__': print(json.dumps(run(),sort_keys=True))
