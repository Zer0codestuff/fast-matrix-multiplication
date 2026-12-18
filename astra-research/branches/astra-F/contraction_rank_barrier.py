#!/usr/bin/env python3
"""Rank-distance lower bounds in one contraction of the affine first-order lift space."""
from collections import Counter
import json
from pathlib import Path
from sys import argv
from lift_core import *
from find_rank3_completion import system
from mod8_family_obstruction import kernel

def annihilator(rows):
    # For columns of the transpose, dependencies span exactly the orthogonal space.
    return kernel([sum(((x>>i)&1)<<j for j,x in enumerate(rows)) for i in range(16)])

def analyze(path,name,N=65536):
    s,terms,T=canonical_library(path);R=residual(terms,s,T);all_slices=[]
    for axis in range(3):
        others=[j for j in range(3) if j!=axis];R_axis=[0]*16
        for n in bits(R):
            a=n//256,n//16%16,n%16
            R_axis[a[axis]]^=1<<(16*a[others[0]]+a[others[1]])
        support=[0]*16
        for n,x in enumerate(terms):
            for i in bits(x[axis]):support[i]|=1<<n
        dim_hist=Counter();nontriv=Counter();tests=[];skip=0
        for x in range(1,N):
            mask=xor_words(support[i] for i in bits(x))
            if mask.bit_count()>40:skip+=1;continue # safe optimization only for exploratory result, not a proof of absence.
            P,S=[annihilator([terms[i][j] for i in bits(mask)]) for j in others]
            A,B=len(P),len(S)
            if min(A,B)<3:continue
            dim_hist[A,B]+=1
            def coords(M,v):return sum(((u&v).bit_count()%2)<<j for j,u in enumerate(M))
            allr=[(coords(P,t[others[0]]),coords(S,t[others[1]])) for t in terms]
            def product(a,b):return sum(b<<(B*i) for i in bits(a))
            raw=xor_words(R_axis[i] for i in bits(x))
            target=xor_words(product(coords(P,1<<(i//16)),coords(S,1<<(i%16))) for i in bits(raw))
            Q=BinaryQuotient.build((product(a,b) for a,b in allr),A*B,target)
            if not Q.target:continue
            nontriv[A,B]+=1
            # One rank-one possibility must project to a summand of the target; enumerate the compact quotient.
            if A+B>21:
                tests.append({'axis':axis,'x':x,'dims':[A,B],'target':hex(target),'quotient_dim':len(Q.free),'bounded_search_skipped':True})
                continue
            seen={};witness=None
            for a in range(1,1<<A):
                for b in range(1,1<<B):
                    q=Q.project(product(a,b))
                    if q==Q.target or q^Q.target in seen:
                        witness=[(a,b),seen.get(q^Q.target)];break
                    seen.setdefault(q,(a,b))
                if witness:break
            rec={'axis':axis,'x':x,'dims':[A,B],'target':hex(target),'quotient_dim':len(Q.free),'rank_at_most_two_witness':witness,'syndromes_tested':len(seen)}
            if witness is None:
                rec.update({'projector_left':P,'projector_right':S,'projected_native':allr})
                print('Barrier in contraction:',rec,flush=True)
                write(name+'_contraction_rank_barrier',rec)
                return
            tests.append(rec)
        all_slices.append({'axis':axis,'dims_tested':{str(k):v for k,v in sorted(dim_hist.items())},'targets_nontrivial':{str(k):v for k,v in sorted(nontriv.items())},'skipped_heavy':skip,'tests':tests})
        print(axis,len(tests),nontriv,flush=True)
        write(name+'_contraction_rank_survey',all_slices)
def write(name,d):Path(name+'.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
if __name__=='__main__':analyze(argv[1],argv[2],int(argv[3]) if len(argv)>3 else 65536)
