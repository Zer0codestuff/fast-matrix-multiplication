from itertools import product, combinations

def projection(q,a,left):
    # q+1 basis coordinates: active 0,...,q-2, then h_A,h_B.
    if not a:return [q-1 if left else q]
    return [a-1 if left else pow(a,-1,q)-1,q if left else q-1]

def basis_put(basis,row,p):
    row={k:v%p for k,v in row.items() if v%p}
    while row:
        k=min(row)
        if k not in basis:
            u=pow(row[k],-1,p)
            basis[k]={c:u*v%p for c,v in row.items()}
            return
        t=row[k]
        for c,v in basis[k].items():
            z=(row.get(c,0)-t*v)%p
            if z:row[c]=z
            elif c in row:del row[c]

def direct(q,p):
    A=q+1
    wedges={s:i for i,s in enumerate(combinations(range(A),2))}
    W=len(wedges)
    basis={}
    for a,b,x in product(range(q),repeat=3):
        y=(a*x+b)%q
        def put(row,vertex,u,v,s):
            if u==v:return
            if u>v:u,v,s=v,u,-s
            k=vertex*W+wedges[u,v]
            row[k]=row.get(k,0)+s
        for t in range(A):
            row={}
            for c in projection(q,x,False): put(row,a*q+b,c,t,-1)
            for c in projection(q,a,True): put(row,q*q+x*q+y,c,t,1)
            basis_put(basis,row,p)
    return A*q**3-len(basis)

def compressed(q,p):
    # All vertex pairs i,j below are indexed by nonzero slope; x_j=j^{-1}.
    av=range(1,q)
    def x(j):return pow(j,-1,q)
    def i(a,b,j,t):return ((a-1)*q+(b%q))*(q-1)**2+(j-1)*(q-1)+(t-1)
    count=q*(q-1)**3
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
        union(i(a,b,j,t),i(a,b,t,j))
        union(i(a,b,j,t),i(t,b+(a-t)*x(j),j,a))
    orb={root(k) for k in range(count)}
    assert len(orb)==q*(q-1)**2+(q-1)*(q-2)*(q-3)//6
    basis={}
    def add(row,a,b,j,t,v):
        k=root(i(a,b,j,t))
        row[k]=row.get(k,0)+v
    for b in range(q):
        for j,t in combinations(av,2):
            # Two active columns at the inactive left vertex (slope 0).
            row={}
            for s in av:
                add(row,t,b-t*x(j),j,s,1)
                add(row,j,b-j*x(t),t,s,-1)
            basis_put(basis,row,p)
            # Two active rows at the inactive right vertex (abscissa 0).
            row={}
            for s in av:
                add(row,j,b,t,s,1)
                add(row,t,b,j,s,-1)
            basis_put(basis,row,p)
        # Compare the two reconstructions at the inactive/inactive edge.
        for t in av:
            row={}
            for s,r in product(av,repeat=2):
                add(row,s,b-s*x(t),t,r,1)
                add(row,t,b,s,r,-1)
            basis_put(basis,row,p)
    return len(orb)-len(basis)

def upper(q,p):
    k=q-1
    return (k*(k-1)*(k-2)//6 + q*k + (4 if p==q else 2)*(k*(k-1)//2-k//2)+(q+1)*k//2)

if __name__=="__main__":
    for q in (2,3,5,7,11,13):
        for p in (2,3,5,7,11,13,101) if q<=7 else (2,q,101):
            N=compressed(q,p)
            if q<=7: assert N==direct(q,p)
            assert N<=upper(q,p),(q,p,N,upper(q,p))
            B=q**3+q*q-N//q
            print(f'Q={q:2}, coefficient F{p:3}, nullity={N:4}, proof upper={upper(q,p):4}, border lower={B}',flush=True)
