from itertools import product, combinations

class Ring:
    def __init__(self,p,poly=0):
        self.p=p
        self.poly=poly
        self.order=p if not poly else 1<<(poly.bit_length()-1)
        self.chr=p
    def add(self,a,b):return (a+b)%self.p if not self.poly else a^b
    def neg(self,a):return (-a)%self.p if not self.poly else a
    def sub(self,a,b):return self.add(a,self.neg(b))
    def mul(self,a,b):
        if not self.poly:return a*b%self.p
        ret=0
        while b:
            if b&1:ret^=a
            a<<=1;b>>=1
            if a&self.order:a^=self.poly
        return ret
    def pow(self,a,b):
        r=1
        while b:
            if b&1:r=self.mul(r,a)
            a=self.mul(a,a);b>>=1
        return r
    def inv(self,a):return self.pow(a,self.order-2)
    def __str__(self):return f'F{self.order}'

def basis_put(basis,row,F):
    row={k:v for k,v in row.items() if v}
    while row:
        k=min(row)
        if k not in basis:
            u=F.inv(row[k])
            basis[k]={c:F.mul(u,v) for c,v in row.items()}
            return
        t=row[k]
        for c,v in basis[k].items():
            z=F.sub(row.get(c,0),F.mul(t,v))
            if z:row[c]=z
            elif c in row:del row[c]

def code(q,F):
    if F.chr==q:return lambda s,y:F.pow(y%q,s)
    z=next(z for z in range(2,F.order) if F.pow(z,q)==1)
    return lambda s,y:F.pow(z,s*y%q)

def direct(q,F):
    A=q+2;av=range(2,q);ah0=q-2;ah1=q-1;bh0=q;bh1=q+1
    r=code(q,F)
    wedges={s:i for i,s in enumerate(combinations(range(A),2))}
    W=len(wedges)
    basis={}
    def Aproj(a):
        if a==0:return [(ah0,1)]
        if a==1:return [(ah1,1)]
        return [(a-2,1),(bh0,1)]
    def Bproj(x,y):
        if x==0:return [(bh0,1)]
        if x==1:return [(bh1,1)]
        j=pow(x,-1,q)
        return [(j-2,1),(ah0,1),(ah1,r(j,y))]
    for a,b,x in product(range(q),repeat=3):
        y=(a*x+b)%q
        def put(row,vertex,u,v,s):
            if u==v:return
            if u>v:u,v,s=v,u,F.neg(s)
            k=vertex*W+wedges[u,v]
            row[k]=F.add(row.get(k,0),s)
        for t in range(A):
            row={}
            for c,h in Bproj(x,y): put(row,a*q+b,c,t,F.neg(h))
            for c,h in Aproj(a): put(row,q*q+x*q+y,c,t,h)
            basis_put(basis,row,F)
    return A*q**3-len(basis)

def compressed(q,F):
    av=range(2,q)
    def x(j):return pow(j,-1,q)
    def idx(a,b,j,t):return ((a-2)*q+(b%q))*(q-2)**2+(j-2)*(q-2)+(t-2)
    count=q*(q-2)**3
    r=code(q,F)
    def rc(a,s,y):return 1 if a==0 else r(s,y)
    parent=list(range(count))
    def root(k):
        while parent[k]!=k:
            parent[k]=parent[parent[k]]
            k=parent[k]
        return k
    def union(k,l):
        k,l=root(k),root(l)
        if k!=l:parent[max(k,l)]=min(k,l)
    for a,b,j,t in product(av,range(q),av,av):
        union(idx(a,b,j,t),idx(a,b,t,j))
        union(idx(a,b,j,t),idx(t,b+(a-t)*x(j),j,a))
    orb={root(k) for k in range(count)}
    k=q-2
    assert len(orb)==q*k*k+k*(k-1)*(k-2)//6
    basis={}
    def add(row,a,b,j,t,v):
        k=root(idx(a,b,j,t))
        row[k]=F.add(row.get(k,0),v)
    def left_inactive(row,a,b,j,t,v):
        y=b+a*x(j);bt=y-t*x(j)
        for s in av:add(row,t,bt,j,s,F.mul(v,rc(a,s,bt+t*x(s))))
    def right_inactive(row,a,b,t,v):
        # x=0; at x=1 everything is zero by the B1 row.
        for s in av:add(row,a,b,t,s,v)
    for b in range(q):
        for j,t in combinations(av,2):
            for a in range(2):
                row={}
                left_inactive(row,a,b,j,t,1)
                left_inactive(row,a,b,t,j,F.neg(1))
                basis_put(basis,row,F)
            row={}
            right_inactive(row,j,b,t,1)
            right_inactive(row,t,b,j,F.neg(1))
            basis_put(basis,row,F)
        for a,t in product(range(2),av):
            row={}
            for s in av:
                left_inactive(row,a,b,s,t,1)
                right_inactive(row,t,b,s,F.neg(rc(a,s,b+t*x(s))))
            basis_put(basis,row,F)
        for j in av:
            row={}
            for s in av:
                left_inactive(row,0,b,j,s,r(s,b))
                left_inactive(row,1,b-x(j),j,s,F.neg(1))
            basis_put(basis,row,F)
        row={}
        for i,s in product(av,repeat=2):
            left_inactive(row,0,b,i,s,r(s,b))
            left_inactive(row,1,b,i,s,F.neg(1))
        basis_put(basis,row,F)
    return len(orb)-len(basis)

def upper(q):
    k=q-2
    # Easy bound: two per nonopposite pair plus Q+1 per opposite pair;
    # all equal at most Q each; at most k^2 distinct exceptions using a chosen pair.
    return k*(k-1)+((q-1)//2)*(q-1)+q*k+k*k

if __name__=="__main__":
    for q,fs in ((3,[Ring(2,7),Ring(3),Ring(7)]),(5,[Ring(2,19),Ring(5),Ring(11)]),
                 (7,[Ring(2,11),Ring(7),Ring(29)]),(11,[Ring(11),Ring(23)]),(13,[Ring(13),Ring(53)]),
                 (17,[Ring(17),Ring(103)]),(19,[Ring(19),Ring(191)])):
        for f in fs:
            N=compressed(q,f)
            if q<=7: assert N==direct(q,f),(q,str(f),N,direct(q,f))
            assert N<=upper(q)
            B=q**3+(q**3-N+q)//(q+1)
            print(f'Q={q:2}, coefficient {str(f):4}, nullity={N:4}, proof upper={upper(q):4}, border lower={B}',flush=True)
