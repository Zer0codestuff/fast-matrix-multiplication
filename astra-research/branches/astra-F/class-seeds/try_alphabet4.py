#!/usr/bin/env python3
"""Sparse activations of residue-zero coordinates; always verify candidate lifts over Z."""
from pathlib import Path
import sys,os,random,math
base=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(base/'km47'),str(base)]
from complete_km import *
from sparse_gauge import restore
from collections import Counter

def pack(v):return sum(1<<j for j in v)
def switch(G,indices,vals):
    H=[[f.copy() for f in r] for r in G]
    for i in indices:H[i//48][i//16%3][i%16]+=vals
    return H

def magnitude4_search(F,T,num,limit):
    model=read(f'km50_candidate{num:03d}_mod8_reduced_quadratic.json')
    C=[int(x,16) for x in model['parameter_masks']];o=int(model['origin'],16)
    P0=Poly(int(model['constant'],16),list(map(lambda x:int(x,16),model['linear'])),[list(map(lambda x:int(x,16),r)) for r in model['quadratic']],model['compressed_equations'])
    s,seed,_=get();J0=[tuple(lowwords(f) for f in r) for r in F];J=list(jacobian(J0,s))
    rng=random.Random(7412026)
    rest=[(y, o^xor_words(C[i] for i in bits(y))) for y in range(1<<len(C)) if not P0.value(y)]
    inputs=[]
    for y,v in rest:
        G=toggle(F,v);zero=0;z=0
        for r in G:
            for f in r:
                for x in f:
                    if x%4==2:zero+=1
                    if x%2:z+=1
        inputs.append((zero+rng.random()*0.1,y,v))
    inputs.sort()
    minimum=2400;tests=Counter()
    for _score,y,v in inputs[:limit]:
        G=toggle(F,v);sign=[];zero=[]
        for i,row in enumerate(G):
            for j,f in enumerate(row):
                for k,x in enumerate(f):
                    g=x%4;f[k]=g if g!=3 else -1
                    vi=48*i+16*j+k
                    if g:sign.append(vi)
                    elif J[vi]:zero.append(vi)
        R=mod8_residual(G,T);L=[J[i] for i in sign]
        Q=BinaryQuotient.build(L,4096,R);Z=[Q.project(J[i]) for i in zero]
        branch=[]
        for t in range(9):
            V=list(range(len(zero)));rng.shuffle(V);Zs=[Z[i] for i in V]
            r=solve(system(Zs),Q.target);assert r is not None
            inds=[zero[V[i]] for i in bits(r)]
            branch.append((len(inds),inds))
        branch=sorted({(n,tuple(ins)) for n,ins in branch})[:3]
        for width,iz in branch:
            tests['activation_cases']+=1
            if width<minimum:minimum=width;print('smallest zero activation set',width,'parameter',y,flush=True)
            L0=system(L);h=solve(L0,R^xor_words(J[i] for i in iz));assert h is not None
            SK=kernel(L);Zs=system(J[i] for i in iz);act_set=set(iz)
            candidates=itertools.chain([0],(1<<i for i in range(min(7,len(SK)))),(rng.getrandbits(len(SK)) for _ in range(14)))
            for z in candidates:
                t=h^xor_words(SK[i] for i in bits(z))
                V=switch(G,[sign[i] for i in bits(t)],4)
                V=switch(V,iz,4)
                V=[[[x if x<=4 else x-8 for x in f] for f in r] for r in V]
                assert all(-3<=x<=4 for row in V for f in row for x in f)
                cs=sparse_counts(V);assert all((a-b)%8==0 for a,b in zip(cs,T))
                r2=sum((((a-b)//8)&1)<<i for i,(a,b) in enumerate(zip(cs,T)))
                e=solve(Zs,r2);tests['sign_trials']+=1
                if e is None:continue
                tests['mod16_solutions']+=1
                H=switch(V,[iz[i] for i in bits(e)],-8)
                if sparse_counts(H)!=T:continue
                ops=read(f'km50_candidate{num:03d}_mod4.json').get('ops',[])
                H=restore(H,ops);A,B=full_tensors(H);assert A==B
                assert [tuple(lowwords(f) for f in t) for t in H[:47]]==seed
                assert all(not a*b*c for a,b,c in (tuple(lowwords(f) for f in r) for r in H[47:]))
                out={'terms':H,'original_sparsifying_ops_still_to_invert':True,'nonzero':sum(bool(v) for row in H for f in row for v in f),'equations_exact':len(A),'parameter_point':y,'zero_activations':list(iz),'alphabet_pre_internal_gauge':[-4,4],'tests':tests}
                write('km50_integer_factors.json',out);print('exact on Z',y,'activate zeros',width,'tests',tests,flush=True);return
    write(f'alphabet4_{num:03d}_experimental_progress.json',{'complete':False,'parameter_points_tried':min(len(inputs),limit),'minimum_zero_activations_observed':minimum,'tests':tests,'result':'no exact scheme in sampled search'})
    print('sampled search only:',tests,flush=True)

if __name__=='__main__':
    num=int(sys.argv[1]) if len(sys.argv)>1 else 3
    F=read(f'km50_candidate{num:03d}_mod4.json')['terms']
    magnitude4_search(F,full_tensors(F)[1],num,int(sys.argv[2]) if len(sys.argv)>2 else 60)
