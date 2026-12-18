#!/usr/bin/env python3
"""Enumerate all reduced mod-4 classes admitting mod 8 for the fixed 50-term binary skeleton."""
from reduce_quadratic import Poly
from climb_precision import derivative_div2_mod2,add_digit
from mod8_family_obstruction import completed,decode,lowwords,pair,reduce
from lift_core import *
from find_rank3_completion import system,solve
from integer_flip_walk import rank3,pair_words,exact_dependency,enc,factor_d
from collections import Counter
from sys import argv
import json
from pathlib import Path


def all_counts(terms):
    B=[0]*4096
    for a,b,c in terms:
        A=[(i,x) for i,x in enumerate(a) if x]
        D=[(j,y) for j,y in enumerate(b) if y]
        E=[(k,z) for k,z in enumerate(c) if z]
        for i,x in A:
            for j,y in D:
                h=256*i+16*j;w=x*y
                for k,z in E:B[h+k]+=w*z
    return B


def residual_t(terms,bit,T):
    vals=all_counts(terms);mask=(1<<bit)-1
    r=0
    for j,(u,v) in enumerate(zip(vals,T)):
        e=u-v;assert not e&mask
        if e>>bit&1:r|=1<<j
    return r


def centered(T,N):return [[[((v+N//2)%N)-N//2 for v in m] for m in r] for r in T]


def eval_family(seed,steps=8192):
    terms,_,T,_=completed()
    model=json.loads(Path(seed).read_text());C=[int(x,16) for x in model['parameter_masks']];origin=int(model['origin'],16);n=len(terms)
    P=Poly(int(model['constant'],16),list(map(lambda x:int(x,16),model['linear'])),[list(map(lambda x:int(x,16),r)) for r in model['quadratic']],model['compressed_equations'])
    B0=[tuple(lowwords(f) for f in t) for t in terms];J=list(jacobian(B0,(16,16,16)));jlin=system(J);Q=BinaryQuotient.build(J,4096,0)
    Bmod=add_digit(terms,1,origin)
    from mod8_family_obstruction import kernel,gauge,reduce
    sp=basis2(gauge(B0));K=[]
    for v in kernel(J):
        u=reduce(sp,v)
        if u:sp[u.bit_length()-1]=u;K.append(u)
    V=[decode(c,n) for c in K];Ps=[decode(c,n) for c in C]
    deformation=[Q.project(derivative_div2_mod2(Bmod,v,(16,16,16))) for v in V]
    cross=[[Q.project(pair(u,v,B0,(16,16,16))) for v in V] for u in Ps]
    prior=Counter();hist=Counter();exact=Counter();records=[];best=None;worst=0;cache=set()
    originalF2=tuple(sorted(B0[:47]))
    for i in range(min(1<<len(C),steps)):
        y=i^(i>>1)
        if i:
            bb=cross[(i&-i).bit_length()-1];deformation=[u^v for u,v in zip(deformation,bb)]
        if P.value(y):continue
        hist['mod8_classes']+=1
        v=origin^xor_words(C[j] for j in bits(y));B=add_digit(terms,1,v)
        r=residual_t(B,2,T);assert not Q.project(r)
        u=solve(jlin,r);assert u is not None
        B=add_digit(B,2,u)
        r=residual_t(B,3,T);g=system(deformation);k=solve(g,Q.project(r))
        if k is None:hist['no_mod16_in_class']+=1;continue
        E=xor_words(K[t] for t in bits(k));B=add_digit(B,2,E)
        RR=residual_t(B,3,T);assert not Q.project(RR)
        z=solve(jlin,RR);assert z is not None
        # Optionally a mod-16 representative can be recovered by adding 8*z.
        I=centered(B,8)
        if all_counts(I)!=T:
            hist['mod16_but_balanced_mod8_not_integral']+=1;continue
        hist['exact_integer_classes']+=1
        assert factor_d(I)==originalF2
        Z0=sum(x!=0 for row in I for m in row for x in m)
        NZ2=sum(x not in (-1,0,1) for row in I for m in row for x in m)
        even_native=sum(x%2==0 and x!=0 for row in I[:47] for m in row for x in m)
        exact[(Z0,NZ2,even_native)]+=1
        # Attempt exact pair dependence in all such variants, not only the sparsest.
        for m in range(3):
            if rank3(pair_words(t,m) for t in I)<50:
                got=exact_dependency(I,m)
                if got is not None:
                    W,c=got;assert all_counts(W)==T
                    return {'rank_reduction':enc(W),'relation':c,'axis':m,'solution_mask':y,'summary':hist,'records':records}
        if best is None or (even_native,Z0,NZ2)<best[0]:
            best=((even_native,Z0,NZ2),I,y);records.append({'score_even_native_total_nonzeros_large_coeffs':best[0],'solution_mask':y,'classes_at_record':hist['mod8_classes']})
            print('record',records[-1],flush=True)
        if hist['mod8_classes']%256==0:print('classes',hist,flush=True)
    return {'rank_reduction':None,'parameter_states_tested':min(1<<len(C),steps),'summary':hist,'records':records,
            'best': None if best is None else {'terms':best[1],'score':best[0],'mask':best[2]},
            'exact_score_histogram':{'-'.join(map(str,k)):v for k,v in sorted(exact.items())}}

def basis2(rows):
    out={}
    for v in rows:
        z=reduce(out,v)
        if z:out[z.bit_length()-1]=z
    return out

if __name__=='__main__':
    step=int(argv[1]) if len(argv)>1 else 8192
    result=eval_family('at50_mod8_reduced_quadratic.json',step)
    Path(f'at50_integer_deformations_{step}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print({k:v for k,v in result.items() if k not in ('best','rank_reduction','exact_score_histogram')},flush=True)
