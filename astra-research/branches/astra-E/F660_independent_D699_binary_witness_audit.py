from itertools import product
import json

def e(j):return 1<<j
def support(v):return (j for j in range(v.bit_length()) if v>>j&1)
def atom(x):return frozenset(product(*(support(v) for v in x)))
def part(x,i,v):return x[:i]+(v,)+x[i+1:]
def total(terms):
    out=set()
    for t in terms:out.symmetric_difference_update(atom(t))
    return frozenset(out)

class Chart:
    def __init__(self,n,clauses,bits,choices):
        self.n=n;self.c=clauses;self.bits=list(bits);self.w=list(choices)
        self.L=[];self.occ={}
        for i,C in enumerate(clauses):
            for j,(v,sign) in enumerate(C):
                assert n>v>=0
                self.occ[i,j]=n+len(self.L)
                self.L.append((i,j,v,sign))
        self.R=n+len(self.L);self.edges=0
        self.T=self.canonical(self.bits,self.w)
        self.valid()
    def valid(self):
        a=list(map(atom,self.T.values()))
        assert all(a) and len(a)==len(set(a))
    def canonical(self,bits,w):
        k=self.R;T={}
        A=[e(j) for j in range(k)]
        B=[e(j) for j in range(k)]
        for v in range(self.n):
            col=e(k+v)
            B[v]^=bits[v]*col
            T['y',v]=(e(v),col,e(1+v)^(bits[v]*e(0)))
        for s,(i,j,v,pos) in enumerate(self.L):
            a=s+self.n
            chosen=(w[i]==j)
            false=(bits[v]^(1 if pos else 0))
            assert not (chosen and false)
            ta=e(k+s);ca=e(k+len(self.L)+i)
            d=e(k+v);c=e(k+self.n+i)
            A[a]^=ta^(ca if chosen else 0)
            A[v]^=ta
            B[a]^=c^(false*d)
            T['y',a]=(e(a),d,e(1+a)^(false*e(0)))
            T['w',a]=(ca,e(a),e(1+k+s)^(chosen*e(0)))
        for j in range(k):T['act',j]=(A[j],B[j],e(0))
        return T
    def flip(self,i,j,k,l):
        a,b=self.T[i],self.T[j]
        assert a[k]==b[k] and l!=k
        o=3-k-l
        ap=part(a,l,a[l]^b[l]);bp=part(b,o,b[o]^a[o])
        assert all(ap) and all(bp) and atom(ap)!=atom(bp)
        assert not {atom(a),atom(b)}&{atom(ap),atom(bp)}
        assert atom(a)^atom(b)==atom(ap)^atom(bp)
        self.T[i],self.T[j]=ap,bp
        self.edges+=1
        self.valid()
    def witness(self,i,jnew):
        a=self.occ[i,self.w[i]];b=self.occ[i,jnew]
        if a==b:return
        # active difference, mask difference, shared B transfer, inverse exposures.
        self.flip(('act',b),('act',a),2,0)
        self.flip(('w',a),('w',b),0,1)
        self.flip(('act',a),('w',a),1,0)
        self.flip(('w',a),('w',b),0,1)
        self.flip(('act',b),('act',a),2,0)
        self.w[i]=jnew
        assert self.T==self.canonical(self.bits,self.w)
    def switch(self,v):
        off=[(s+self.n,i,j) for s,(i,j,l,_) in enumerate(self.L) if l==v]
        for L,i,j in off:
            if self.w[i]==j:
                z=next(t for t,(a,sign) in enumerate(self.c[i]) if t!=j and self.bits[a]==sign)
                self.witness(i,z)
        def A(l):return ('act',l)
        def Y(l):return ('y',l)
        for L,_,_ in off:
            self.flip(A(v),A(L),2,0)
            self.flip(Y(v),Y(L),1,0)
        self.flip(A(v),Y(v),0,1)
        for L,_,_ in reversed(off):
            self.flip(Y(v),Y(L),1,0)
            self.flip(A(v),A(L),2,0)
        self.bits[v]^=1
        assert self.T==self.canonical(self.bits,self.w)

def fixture(g):
    clauses=[[(0,int(j%3!=1)),(2*j+1,1),(2*j+2,1)] for j in range(g)]
    bits=[1]+[1]*(2*g)
    C=Chart(len(bits),clauses,bits,[0 if c[0][1] else 1 for c in clauses])
    reference=total(C.T.values())
    for i in range(g):
        C.witness(i,1)
        C.witness(i,2)
    for i in range(g):
        if clauses[i][0][1]:C.witness(i,0)
    C.switch(0)
    for i in range(g):
        if not clauses[i][0][1]:C.witness(i,0)
    C.switch(0)
    assert total(C.T.values())==reference
    return dict(occurrences=g,strict_elementary_edges=C.edges,count=len(C.T),nonzero_Brent=len(reference))
if __name__=='__main__':print(json.dumps([fixture(g) for g in (1,2,5,12,31)],indent=2,sort_keys=True))
