#!/usr/bin/env python3
"""Try exact affine mod-4 completion with three added rank-one terms; stop on first certified witness."""
from lift_core import *
from verify_rankone_pair_compatibility import rank1_with_slice
from prepare_rankone_rescue import load_pairs
from random import Random
import json
from sys import argv


def system(cols):
    p={}
    for i,c in enumerate(cols):
        x,y=c,1<<i
        while x:
            h=x.bit_length()-1
            if h not in p:p[h]=(x,y);break
            u,v=p[h];x^=u;y^=v
    return p


def solve(p,t):
    x=t;y=0
    while x:
        h=x.bit_length()-1
        if h not in p:return None
        a,b=p[h];x^=a;y^=b
    return y


def candidate_masks(filebase,Q,R,s):
    pairs=load_pairs('at47_two_slice_'+filebase+'_results.txt')
    data={}
    for line in open('at47_rankone_rescue_'+filebase+'_results.txt'):
        f=line.split()
        if f[0]!='witness':continue
        i,side,a,b,nn,*ns=map(int,f[1:]);axis,x=pairs[i][2*side:2*side+2];u,y=pairs[i][2*(1-side):2*(1-side)+2]
        dest=data.setdefault((u,y),{})
        for j in range(1<<nn):
            v=b^xor_words(ns[t] for t in bits(j));assert v
            f,A=rank1_with_slice(s,axis,x,a,v)
            q=Q.target^Q.project(A);dest.setdefault(q,f)
    return data


def search(filebase='wide',limit=0):
    s,terms,T=canonical_library('alphatensor_factorizations_f2.npz');R=residual(terms,s,T)
    J=list(jacobian(terms,s));Q=BinaryQuotient.build(J,4096,R);n=len(Q.free)
    data=candidate_masks(filebase,Q,R,s);rng=Random(5842842)
    masks=[rng.getrandbits(n) for _ in range(64)]
    comp=lambda v:sum(((p&v).bit_count()%2)<<j for j,p in enumerate(masks))
    checked=0
    for (axis,x),targets in sorted(data.items()):
        free=[j for j in range(3) if j!=axis]
        As=sorted(set(1<<j for j in range(16))|{q[free[0]] for q in terms}|{(1<<j)|(1<<k) for j in range(16) for k in range(j+1,16)})
        colmat={a:[Q.project(rank1_with_slice(s,axis,x,a,1<<j)[1]) for j in range(16)] for a in As}
        pmat={a:[comp(v) for v in C] for a,C in colmat.items()}
        ctargets={t:comp(t) for t in targets}
        for p,a in enumerate(As):
            for b in As[p+1:]:
                c=system(pmat[a]+pmat[b]);checked+=1
                for t,f in targets.items():
                    ans=solve(c,ctargets[t])
                    if ans is None:continue
                    sol=solve(system(colmat[a]+colmat[b]),t)
                    if sol is None:continue
                    u=sol&65535;v=sol>>16
                    if not u or not v:continue
                    f1,A=rank1_with_slice(s,axis,x,a,u);f2,B=rank1_with_slice(s,axis,x,b,v)
                    extra=[f,f1,f2];total=xor_words(rank1(*x,s) for x in extra)
                    beta=R^total
                    corrections=solve(system(J),beta);assert corrections is not None
                    return {'extra':extra,'checked_row_pairs':checked,'binary_factor_corrections':list(bits(corrections)),
                            'seed':'AlphaTensor factorization 4,4,4 on public snapshot','extra_ranks_mod4':3,
                            'sha256_npz':hashlib.sha256(Path('alphatensor_factorizations_f2.npz').read_bytes()).hexdigest()}
            if limit and checked>=limit:return {'checked_row_pairs':checked,'found':False,'complete_family':False}
    return {'checked_row_pairs':checked,'found':False,'complete_family':True}

if __name__=='__main__':
    print(json.dumps(search(argv[1] if len(argv)>1 else 'wide',int(argv[2]) if len(argv)>2 else 0),indent=2))
