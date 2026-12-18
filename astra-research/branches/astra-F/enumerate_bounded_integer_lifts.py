#!/usr/bin/env python3
"""Complete bounded-alphabet enumeration within the fixed mod-4 gauge section."""
from enumerate_integer_deformations import residual_t,all_counts
from reduce_quadratic import Poly
from mod8_family_obstruction import completed,decode,lowwords,kernel,toggle
from lift_core import *
from find_rank3_completion import system,solve
from integer_flip_walk import rank3,pair_words,exact_dependency,enc
from collections import Counter
from sys import argv
import json
from pathlib import Path


def search():
    start,_,T,_=completed()
    model=json.loads(Path('at50_mod8_reduced_quadratic.json').read_text());C=[int(x,16) for x in model['parameter_masks']];origin=int(model['origin'],16)
    P=Poly(int(model['constant'],16),list(map(lambda x:int(x,16),model['linear'])),[list(map(lambda x:int(x,16),r)) for r in model['quadratic']],model['compressed_equations'])
    J=list(jacobian([tuple(lowwords(f) for f in t) for t in start],(16,16,16)))
    fail=Counter();scores=Counter();dimensions=Counter();best=None;changes=[];param=0;extras=set()
    for y in range(1<<len(C)):
        if P.value(y):continue
        param+=1
        v=origin^xor_words(C[i] for i in bits(y));B=toggle(start,v)
        signs=[];D=[]
        for k,r in enumerate(B):
            v=[]
            for i,A in enumerate(r):
                f=[]
                for j,a in enumerate(A):
                    b=a%4
                    if b==2:signs.append(48*k+16*i+j)
                    f.append(b if b!=3 else -1)
                v.append(f)
            D.append(v)
        r=residual_t(D,2,T);Js=[J[i] for i in signs];g=system(Js);s=solve(g,r)
        es=sum(i<47*48 for i in signs)
        fail['minimum_even_native_residue_in_section']=min(fail.get('minimum_even_native_residue_in_section',2400),es)
        if s is None:fail['mod8_impossible_in_bounded_alphabet']+=1;continue
        K=kernel(Js);dimensions[len(K)]+=1
        if len(K)>20:
            fail['unsearched_large_sign_kernel']+=1;continue
        success=False
        for i in range(1<<len(K)):
            frac=s^xor_words(K[j] for j in bits(i));U=[[r.copy() for r in row] for row in D]
            for l in bits(frac):
                j=signs[l];assert U[j//48][(j//16)%3][j%16]==2;U[j//48][(j//16)%3][j%16]=-2
            if all_counts(U)!=T:continue
            success=True
            q=[]
            for T1 in U[47:]:
                even=[i for i,f in enumerate(T1) if not any(x&1 for x in f)];assert len(even)==1
                q.append(tuple(sum(((x//2 if i==even[0] else x)&1)<<j for j,x in enumerate(f)) for i,f in enumerate(T1)))
            assert all(all(x) for x in q)
            extras.add(tuple(sorted(q)))
            nz=sum(x!=0 for row in U for v in row for x in v)
            scores[(es,nz,len(signs))]+=1
            for axis in range(3):
                if rank3(pair_words(t,axis) for t in U)<50:
                    got=exact_dependency(U,axis)
                    if got:
                        R,d=got;assert all_counts(R)==T
                        return {'rank_reduction':enc(R),'axis':axis,'relation':d,'mask':y,'summary':fail}
            if best is None or (es,nz,len(signs))<best[0]:
                best=((es,nz,len(signs)),U,y,frac);changes.append({'score_even_native_total_nonzeros_large_coeffs':best[0],'solution_mask':y,'bound_classes_checked_at_record':param})
                print(changes[-1],flush=True)
        if not success:fail['passes_restricted_mod8_but_no_integer_lift']+=1
        else:fail['integer_classes']+=1
    return {'rank_reduction':None,'parameter_states_tested':1<<len(C),'classes_viable_mod8_unrestricted':param,
            'summary':fail,'extra_correction_triples':sorted(extras),'record_history':changes,'linear_sign_kernel_histogram':dimensions,
            'best': None if best is None else {'terms':best[1],'score':best[0],'mask':best[2],'flip_bits':hex(best[3])},
            'exact_score_histogram':{'-'.join(map(str,k)):v for k,v in sorted(scores.items())}}

if __name__=='__main__':
    R=search();Path('at50_bounded_integer_deformations.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
    print({k:v for k,v in R.items() if k not in ('best','rank_reduction','exact_score_histogram')},flush=True)
