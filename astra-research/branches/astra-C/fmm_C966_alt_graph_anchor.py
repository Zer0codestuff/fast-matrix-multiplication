from random import Random

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def mul(a,b): return (a[0]*b[0]+a[1]*b[2], a[0]*b[1]+a[1]*b[3],
                     a[2]*b[0]+a[3]*b[2], a[2]*b[1]+a[3]*b[3])
def witness(edges, anchor, xs, ys):
    verts={x for e in edges for x in e}
    assert anchor in verts
    s={i:mul(xs[i],sub(ys[anchor],ys[i])) for i in verts-{anchor}}
    s[anchor]=(0,0,0,0)
    ret={}
    for i,j in edges:
        p=mul(sub(xs[i],xs[j]),sub(add(ys[i],ys[j]),ys[anchor]))
        ret[i,j]=sub(add(p,s[i]),s[j])
    return ret,len(edges)+len(s)-1

def sparse_polynomial(edges, anchor):
    # Independent coefficient-level oracle. Each ordered monomial stores an integer.
    from collections import Counter
    def product(a,b):
        d=Counter()
        for i,v in a:
            for j,w in b:
                d[i,j]+=v*w
        return d
    for i,j in edges:
        i_gate=product([(i,1)],[(anchor,1),(i,-1)])
        j_gate=product([(j,1)],[(anchor,1),(j,-1)])
        patch=product([(i,1),(j,-1)],[(i,1),(j,1),(anchor,-1)])
        patch.update(i_gate)
        patch.subtract(j_gate)
        assert {k:v for k,v in patch.items() if v}=={(i,j):1,(j,i):-1}

def main():
    rg=Random(966)
    count=bad_swapped=0
    cases=0
    for n in range(1,13):
        for m in range(1,13):
            for _ in range(15):
                edges=[(i,n+j) for i in range(n) for j in range(m) if rg.random()<0.45]
                edges += [(i,j) for i in range(n) for j in range(i+1,n) if rg.random()<0.45]
                edges += [(n+i,n+j) for i in range(m) for j in range(i+1,m) if rg.random()<0.45]
                if not edges: continue
                a=rg.choice(list({v for e in edges for v in e}))
                sparse_polynomial(edges,a)
                for side in range(2):
                    x=[tuple(rg.randrange(-5,6) for _ in range(4)) for i in range(n+m)]
                    y=[tuple(rg.randrange(-5,6) for _ in range(4)) for i in range(n+m)]
                    ret,r=witness(edges,a,x,y)
                    assert r==len(edges)+len({v for e in edges for v in e})-1
                    for i,j in edges:
                        want=sub(mul(x[i],y[j]),mul(x[j],y[i]))
                        assert want==ret[i,j]
                        count+=1
                        if side==0:
                            wrong=sub(mul(y[j],x[i]),mul(y[i],x[j]))
                            bad_swapped+=wrong!=ret[i,j]
                cases+=1
    print(cases,'nonempty random general masks;',count,'M2(Z) outputs;',bad_swapped,'wrong order detected.')
if __name__=='__main__':main()
