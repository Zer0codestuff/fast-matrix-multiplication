"""Universal exact 13-variable factor model for the two-orientation edge packet."""
from fractions import Fraction as F
from collections import Counter
import json
from time import perf_counter
from pathlib import Path
from sympy import sympify
import five_cut_symbolic as z
from five_cut_symbolic import K,m,co,init,row_options
from five_cut_symbolic_relations import as_tuple
from six_cut_partial_symbolic import PartialCut
from instantiate_symbolic_sparse import ConcreteState,marked_key,boundary,expressions
from partial_chain_symbolic import terminal_coords
from edge_pair_abstract import abstract
from rankone_slice_locus_packets import kernel
HERE=Path(__file__).resolve().parent

def setup(with_fresh=False):
    init(5);Q=json.load(open(HERE/'six-cut-partial-scout-d9.json'));P=PartialCut(Q['results'][4],Q['d']);z.cuts.append(P)
    S=ConcreteState(6)
    for r in json.load(open(HERE/'five-cut-symbolic-relations.json')):
        if 'merge' in r:
            G,H=as_tuple(r['merge']);c=K.from_expr(sympify(r['coeff']));S.mods.append((1,G,{H:c}))
        else:
            G=as_tuple(r['pivot']);q={as_tuple(k):K.from_expr(sympify(v)) for k,v in r['relation']};S.mods.append((r['factor'],G,q))
    for r in json.load(open(HERE/'partial-a2-merge-certificate-e12.json'))['steps']:
        L,R=as_tuple(r['src']),as_tuple(r['dst']);j=r['factor'];w=K.from_expr(sympify(r['ratio']));S.mods.append((j,R,{L:-w}))
    rr=json.load(open(HERE/'fixed-global-symbolic-relation-from-D.json'));P=as_tuple(rr['pivot']);W={as_tuple(k):K.from_expr(sympify(v)) for k,v in rr['relation']};S.mods.append((1,P,W))
    marks=[]
    for r in json.load(open(HERE/'marked-symbolic-relations.json')):
        v=as_tuple(r['pivot']);W={as_tuple(k):K.from_expr(sympify(q)) for k,q in r['relation']};marks.append((v[2],W))
    def c(k,T,u,v):
        w=S.c(k,T,u,v)
        if k==1:
            for a in z.vs(*T[1]):
                d=marked_key(T,a)
                for slot,W in marks:
                    if d in W:w-=W[d]*S.c(1,('boundary',(a,),slot),u,v)
        return w
    q=json.load(open(HERE/'dense-global-pivot-symbolic-relation.json'));V={as_tuple(k):K.from_expr(sympify(v)) for k,v in q['relation']}
    def f(j,T,u,v):
        if j==1 and T in V:return c(j,T,u,v)-V[T]*(c(1,boundary(15),u,v)-c(1,boundary(23),u,v))
        return c(j,T,u,v)
    if not with_fresh:return f
    Z=expressions(c,True)
    def ff(j,T,u,v):
        if T[0]!='C17':return f(j,T,u,v)
        k=T[2];w=Z[k](j,T,u,v)
        if j==1 and T in V:w-=V[T]*(c(1,boundary(15),u,v)-c(1,boundary(23),u,v))
        return w
    return ff

def run():
    start=perf_counter();f=setup();T=abstract();base=('edge',(6,7),0);n=24;records=[];delmap=[set(),set(),{(0,2)}]
    def swap(u):return u[0],13-u[1] if u[1] in (6,7) else u[1]
    for j in range(3):
        U=[[x[j][i] for w,x in T] for i in range(13)];B=kernel(U,24);assert len(B)==11
        D={};maxpieces=0
        for u,v in terminal_coords(base,j,delmap):
            A=[f(j,('edge',(6,7),i%12),u if i<12 else swap(u),v if i<12 else swap(v)) for i in range(24)]
            for k,q in enumerate(B):
                t=sum((K(x.numerator)/x.denominator*y for x,y in zip(q,A) if x and y),z.zero)
                if t:
                    print('not zero',j,k,u,v,t,flush=True)
                    raise ArithmeticError
            maxpieces=max(maxpieces,sum(map(bool,A)));D[u,v]=A
        records.append(dict(factor=j,rows=len(D),kernel_relations=len(B),equations=len(D)*len(B),max_nonzero_per_row=maxpieces))
        print(records[-1],round(perf_counter()-start,1),flush=True)
    (HERE/'abstract-edge-pair-Qm-certification.json').write_text(json.dumps(dict(domain='integer d>=8, m=d−6',abstract_dimension=13,factor_maps=records),indent=2))
if __name__=='__main__':run()
