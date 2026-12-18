#!/usr/bin/env python3
"""Exact elimination of all linear consequences of the mod-8 obstruction polynomial."""
from mod8_family_obstruction import *
from dataclasses import dataclass


@dataclass
class Poly:
    c:int
    l:list
    q:list
    size:int

    def value(self,x):
        idx=list(bits(x));m=self.c^xor_words(self.l[i] for i in idx)
        for p,i in enumerate(idx):m^=xor_words(self.q[i][j] for j in idx[:p])
        return m
    def polar(self,x,y):
        ux=list(bits(x));uy=list(bits(y));z=0
        for i in ux:
            for j in uy:
                if i!=j:z^=self.q[max(i,j)][min(i,j)]
        return z
    def substitute(self,x,X):
        c=self.value(x)
        return Poly(c,[self.value(x^u)^c for u in X],
                    [[self.polar(u,v) for v in X[:i]] for i,u in enumerate(X)],self.size)


def polynomial(terms):
    _,T=full_tensors(terms);s=(16,16,16);n=len(terms)
    base=mod8_residual(terms,T);terms2=[tuple(lowwords(f) for f in t) for t in terms]
    J=list(jacobian(terms2,s));Q=BinaryQuotient.build(J,4096,base);K=kernel(J)
    G=gauge(term_masks=terms2)
    for g in G:assert xor_words(J[i] for i in bits(g))==0
    sp=basis(G);gdim=len(sp);C=[]
    for v in K:
        r=reduce(sp,v)
        if r:sp[r.bit_length()-1]=r;C.append(r)
    V=[decode(c,n) for c in C]
    lin=[Q.project(mod8_residual(toggle(terms,c),T)^base) for c in C]
    quad=[[Q.project(pair(v,u,terms2,s)) for u in V[:i]] for i,v in enumerate(V)]
    return Poly(Q.target,lin,quad,len(Q.free)),C,Q,J,T


def transform(P):
    X=BinaryQuotient.build([p for row in P.q for p in row],P.size,P.c)
    lin=[X.project(j) for j in P.l]
    s=system(lin);d=len(s);a=solve(s,X.target)
    if a is None:return d,None,None
    K=kernel(lin)
    assert len(K)+d==len(lin)
    return d,a,K


def compress(P):
    # Coordinate map in the span of coefficient vectors, since outside coordinates vanish identically.
    seq=[P.c,*P.l,*[x for row in P.q for x in row]];B=system(seq)
    piv=basis(seq);L={k:i for i,k in enumerate(sorted(piv))}
    # Taking just the pivot coordinates is injective on the span.
    f=lambda x:sum(((x>>j)&1)<<i for j,i in L.items())
    return Poly(f(P.c),list(map(f,P.l)),[list(map(f,row)) for row in P.q],len(L))


def process(terms):
    P,C,Q,J,T=polynomial(terms);origin=0;dims=[]
    # Check relaxed monomial decode before any parameter substitutions.
    while True:
        d,a,K=transform(P)
        dims.append({'parameters':len(C),'independent_linear_constraints':d,'quadratic_rank':len(basis([p for row in P.q for p in row]))})
        print(dims[-1],flush=True)
        if a is None:return None,None,dims
        if not d:break
        origin^=xor_words(C[i] for i in bits(a))
        C=[xor_words(C[i] for i in bits(v)) for v in K]
        P=P.substitute(a,K)
    P=compress(P)
    return (P,origin,C),J,dims


def report(terms,filebase='at50_displayed'):
    sol,J,steps=process(terms)
    if sol is None:return {'linear_consequence_obstructed':True,'steps':steps}
    P,origin,C=sol
    return {'steps':steps,'compressed_equations':P.size,'constant':hex(P.c),'linear':list(map(hex,P.l)),
            'quadratic':[list(map(hex,r)) for r in P.q],'origin':hex(origin),'parameter_masks':list(map(hex,C))}

if __name__=='__main__':
    x=completed()[0] if len(argv)==1 else json.loads(open(argv[1]).read())['terms']
    ans=report(x);Path('at50_mod8_reduced_quadratic.json').write_text(json.dumps(ans,indent=2)+'\n')
    print({k:v for k,v in ans.items() if not isinstance(v,list)},flush=True)
