#!/usr/bin/env python3
"""For each remaining slice pair, eliminate one arbitrary slice and test the other rank-one matrix."""
from lift_core import *
from prepare_slice_pairs import slice_cols
from random import Random
import struct,json


def load_pairs(resultfile):
    out=[]
    for line in open(resultfile):
        if line.startswith('survivor '):
            i,j,a,x,b,y=map(int,line.split()[1:]);out.append((a,x,b,y))
    return out


def cases(seed,resultfile):
    shape,terms,T=canonical_library(seed)
    R=residual(terms,shape,T)
    Q=BinaryQuotient.build(jacobian(terms,shape),4096,R);d=len(Q.free)
    found=[]
    for ab in load_pairs(resultfile):
        a,x,b,y=ab
        U=list(map(Q.project,slice_cols(shape,a,x)))
        V=list(map(Q.project,slice_cols(shape,b,y)))
        P=BinaryQuotient.build(V,d,Q.target)
        reverse=BinaryQuotient.build(U,d,Q.target)
        projected=list(map(P.project,U));projected_reverse=list(map(reverse.project,V))
        Qall=BinaryQuotient.build(U+V,d,Q.target)
        found.append({'pair':ab,'full_slice_survivor':not Qall.target,
                      'rank1_in_first':(P.target,projected,len(P.free)),
                      'rank1_in_second':(reverse.target,projected_reverse,len(reverse.free))})
    return found


def prepare(seed,resultfile,output):
    case_data=cases(seed,resultfile)
    raw=struct.pack('<4sI',b'SLR1',2*len(case_data));meta=[]
    for i,rec in enumerate(case_data):
        a,x,b,y=rec['pair']
        mini={'pair':rec['pair'],'full_slice_survivor':rec['full_slice_survivor'],'orientations':[]}
        for side,key in enumerate(('rank1_in_first','rank1_in_second')):
            rhs,cols,d=rec[key]
            rng=Random(1397237+7*i+side)
            masks=[rng.getrandbits(d) for s in range(64)]
            proj=lambda v:sum(((poly&v).bit_count()%2)<<j for j,poly in enumerate(masks))
            rr=proj(rhs); assert rr
            raw+=struct.pack('<IIQ',i,side,rr)+b''.join(struct.pack('<Q',proj(col)) for col in cols)
            mini['orientations'].append({'rhs':hex(rr),'quotient_dimension':d,'seed':1397237+7*i+side})
        meta.append(mini)
    Path(output+'.bin').write_bytes(raw)
    Path(output+'.json').write_text(json.dumps({'binary_sha256':hashlib.sha256(raw).hexdigest(),'cases':meta},indent=2)+'\n')
    print(len(case_data),'pairs;',sum(rec['full_slice_survivor'] for rec in case_data),'survive full arbitrary slice test')

if __name__=='__main__':
    import sys
    family=sys.argv[1] if len(sys.argv)>1 else 'native'
    prepare('alphatensor_factorizations_f2.npz','at47_two_slice_'+family+'_results.txt','at47_rankone_rescue_'+family)
