"""Exact mixed-jet restriction replay, including cyclic block interactions."""
from collections import defaultdict
from itertools import product
from fractions import Fraction
import json


def add(a,b,p):
    return tuple((x+y)%p for x,y in zip(a,b))


def neg(a,p):
    return tuple(-x%p for x in a)


def mul(a,b,p):
    x,l,r,m=a; y,L,R,M=b
    return (x*y%p,(x*L+l*y)%p,(x*R+r*y)%p,
            (x*M+m*y+l*R+r*L)%p)


def inv(a,p):
    x,l,r,m=a; z=pow(x,-1,p)
    return (z,-l*z*z%p,-r*z*z%p,(2*l*r*z*z*z-m*z*z)%p)


def do(op,a,b,p):
    if op=="+": return add(a,b,p)
    if op=="-": return add(a,neg(b,p),p)
    if op=="*": return mul(a,b,p)
    if op=="/": return mul(a,inv(b,p),p)
    raise ValueError(op)


def fixture(shape,p,pattern):
    a,b,c0=shape
    al,bl,cl=a*b,b*c0,a*c0
    l=al+bl
    values=[(i*i+3*i+1)%p for i in range(l)]
    values.extend(range(p))
    one=l+1; zero=l
    G=[]; out=[]; c=len(values)
    def gate(op,x,y):
        G.append((op,x,y))
        return c+len(G)-1
    for i,k in product(range(a),range(c0)):
        terms=[]
        for j in range(b):
            x=i*b+j; y=al+j*c0+k
            term=gate("*",x,y)
            recompute=gate("*",x,y)
            m=gate("+",term,recompute)
            term=gate("-",m,recompute)
            u=gate("-",x,l+values[x])
            mixed=gate("*",u,y)
            den=gate("+",one,mixed)
            altered=gate("*",term,den)
            ans=gate("/",altered,den)
            terms.append(ans)
        acc=zero
        for leaf in terms: acc=gate("+",acc,leaf)
        out.append(acc)

    def global_jet(i=None,j=None):
        jets=[(a,int(k==i),int(k==j),0) for k,a in enumerate(values)]
        for op,x,y in G: jets.append(do(op,jets[x],jets[y],p))
        return jets

    baseline=[J[0] for J in global_jet()]
    baseG=range(len(G))
    if pattern=="epochs":
        group={c+g:g//7 for g in baseG}
        is_prefix=True
    else:
        group={c+g:g%3 for g in baseG}
        is_prefix=False
    blocks=defaultdict(list)
    for g in baseG: blocks[group[c+g]].append(c+g)
    ins={k:set() for k in blocks}; outs={k:set() for k in blocks}
    arcs=set()
    for k,ops in blocks.items():
        for q in ops:
            for t in G[q-c][1:]:
                if l<=t<c: continue
                if t<c or group[t]!=k:
                    ins[k].add(t)
                    if t>=c:
                        outs[group[t]].add(t)
                        arcs.add((group[t],k))
    for q in out: outs[group[q]].add(q)
    if not is_prefix:
        assert any((v,u) in arcs for u,v in arcs)
    L={}; H={}
    for k,ops in blocks.items():
        I=sorted(ins[k]); O=sorted(outs[k])
        def local(a=None,b=None,m=None):
            data={j:(baseline[j],0,0,0) for j in range(l,c)}
            data.update({j:(baseline[j],int(j==a),int(j==b),int(j==m)) for j in I})
            for q in ops:
                op,x,y=G[q-c]
                data[q]=do(op,data[x],data[y],p)
            return data
        for q in O: L[q]={}; H[q]=[]
        for z in I:
            data=local(m=z)
            for q in O:
                a=data[q][3]
                if a:
                    assert z<q
                    L[q][z]=a
        for s,t in product(I,repeat=2):
            data=local(a=s,b=t)
            for q in O:
                v=data[q][3]
                if v:
                    assert s<q and t<q
                    H[q].append((s,t,v))
    # Compose the reverse linear map of each cut polynomial.
    prop={q:{} for q in L}
    for target,q in enumerate(out): prop[q][target]=1
    for q in sorted(L,reverse=True):
        for e,w in L[q].items():
            if e<c: continue
            assert e in prop
            for z,cx in prop[q].items():
                prop[e][z]=(prop[e].get(z,0)+w*cx)%p

    X=[global_jet(i=i) for i in range(al)]
    Y=[global_jet(j=al+j) for j in range(bl)]
    checked=0
    for i,j in product(range(al),range(bl)):
        coeff=[0]*cl
        for q in sorted(H):
            m=sum(X[i][s][1]*Y[j][t][2]*v for s,t,v in H[q])%p
            for z,w in prop[q].items(): coeff[z]=(coeff[z]+m*w)%p
        direct=global_jet(i=i,j=al+j)
        for k,q in enumerate(out):
            want=int(i//b==k//c0 and i%b==j//c0 and j%c0==k%c0)
            assert coeff[k]==want==direct[q][3]
            checked+=1
    return dict(shape=shape,p=p,partition=pattern,blocks=len(blocks),brent=checked,
                local_hessian_nonzeros=sum(len(v) for v in H.values()),
                largest_local_ports=max(len(ins[k])+len(outs[k]) for k in blocks),
                processor_or_epoch_edges=len(arcs))

def omega(shape):
    a,b,c=sorted(shape,reverse=True)
    if c*(a+b)<=a*b:
        return a+b
    ss=a*b+a*c+b*c
    return ss*ss/(4*a*b*c)


def profile():
    counts=dict(interior_contact=0,flat_residual=0,large_memory_tiles=0)
    for shape in product(range(7),repeat=3):
        a,b,c=sorted(map(Fraction,shape))
        for mu2 in range(2*int(b+c)+1):
            mu=Fraction(mu2,2)
            if mu<=2*a:
                residual=[x-mu/2 for x in (a,b,c)]
                x,y,z=residual
                w=omega(residual)
                assert mu+w>=b+c
                if x*(y+z)>y*z:
                    pp=x*y*z
                    ss=x*y+x*z+y*z
                    r=[1/(ss-2*pp/v) for v in residual]
                    hh=1/sum(1/k for k in r)
                    D=sum(r)-hh
                    W=sum((sum(residual)-d)*k for d,k in zip(residual,r))
                    U=sum(((a+b+c)-d)*k for d,k in zip((a,b,c),r))
                    assert W/D==w
                    assert (U-mu*hh)/D==mu+w
                    counts["interior_contact"]+=1
                else:
                    assert mu+w==b+c
                    counts["flat_residual"]+=1
            if 2*a<=mu<=b+c:
                t1=a
                t2=max(a,mu-c)
                t3=mu-t2
                assert a<=t2<=min(b,mu-a) and a<=t3<=min(c,mu-a)
                assert max(t1+t2,t1+t3,t2+t3)==mu
                assert mu+(b-t2)+(c-t3)==b+c
                counts["large_memory_tiles"]+=1
    assert 1+omega([Fraction(7,2),Fraction(5,2),Fraction(3,2)])==Fraction(5881,840)
    assert Fraction(6,7)*omega(list(map(Fraction,(4,3,2))))+1==Fraction(197,28)
    return counts


if __name__=="__main__":
    shapes=((2,2,2),(3,3,3),(1,3,2),(3,1,2),(2,3,1),(2,4,3),(3,2,4),(4,3,2))
    rows=[fixture(n,p,s) for n,p,s in product(shapes,(2,3,5),("epochs","interleaved"))]
    print(json.dumps(dict(fixtures=rows,brent=sum(v["brent"] for v in rows),
                          profile=profile()),indent=2,sort_keys=True))

