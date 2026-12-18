#!/usr/bin/env python3
"""Prepare compressed exact mod-4 quotient test for pairs of arbitrary slice corrections."""
from lift_core import *
from matrix_slice_view import basis
from hashlib import sha256
from pathlib import Path
from random import Random
import json,struct


def slice_cols(shape,axis,x):
    p=[0,0,0];p[axis]=x
    j,k=[i for i in range(3) if i!=axis]
    for a in range(shape[j]):
        p[j]=1<<a
        for b in range(shape[k]):
            p[k]=1<<b
            yield rank1(*p,shape)


def build(seed,filebase,width=512,weight2=False):
    shape,terms,T=canonical_library(seed)
    R=residual(terms,shape,T)
    J=list(jacobian(terms,shape));Q=BinaryQuotient.build(J,4096,R);d=len(Q.free)
    rng=Random(7412026)
    sketch=[rng.getrandbits(d) for _ in range(width)]
    def H(v):return sum(((x&v).bit_count()%2)<<i for i,x in enumerate(sketch))
    dual=[Q.lift_dual(x) for x in sketch]
    target=H(Q.target);q=[H(u) for u in Q.q]
    assert target and all(not xor_words(q[i] for i in bits(v)) for v in J)
    assert target==sum(((w&R).bit_count()%2)<<i for i,w in enumerate(dual))
    words=(width+63)//64
    def pack(v):return v.to_bytes(words*8,'little')
    seq=[];table=[]
    C=[set(1<<j for j in range(shape[i]))|{t[i] for t in terms} for i in range(3)]
    if weight2:
        for i in range(3):C[i].update((1<<j)|(1<<k) for j in range(shape[i]) for k in range(j+1,shape[i]))
    for axis,ss in enumerate(C):
        for x in sorted(ss):
            cols=[xor_words(q[i] for i in bits(v)) for v in slice_cols(shape,axis,x)]
            rows=list(basis(cols).values())
            table.append({'axis':axis,'direction':x,'compressed_dimension':len(rows)})
            seq.append(struct.pack('<III',axis,x,len(rows))+b''.join(map(pack,rows)))
    raw=struct.pack('<4sII',b'SLP1',width,len(seq))+pack(target)+b''.join(seq)
    Path(filebase+'.bin').write_bytes(raw)
    meta={'npz_sha256':sha256(Path(seed).read_bytes()).hexdigest(),'binary_sha256':sha256(raw).hexdigest(),
          'rank':len(terms),'jac_rank':len(Q.basis),'residual_weight':R.bit_count(),'quotient_dim':d,
          'width':width,'projection_seed':7412026,'family':'coordinate and native directions'+(' and all coordinate pair sums' if weight2 else ''),
          'directions':table,'compressed_right_hand_side':hex(target),'dual_functionals':[hex(w) for w in dual]}
    Path(filebase+'.json').write_text(json.dumps(meta,indent=2)+'\n')
    # a small independently checkable one-vector certificate for known baseline
    weight,j=min((Q.lift_dual(1<<i).bit_count(),i) for i in bits(Q.target));z=Q.lift_dual(1<<j)
    assert all(not ((z&v).bit_count()%2) for v in J) and (z&R).bit_count()%2
    Path(filebase.split('_two_slice_')[0]+'_simple_dual.json').write_text(json.dumps({'npz_sha256':meta['npz_sha256'],'weight':weight,'rows':list(bits(z))},indent=2)+'\n')
    print('directions by axis:',[len(x) for x in C],'; dims',min(x['compressed_dimension'] for x in table),max(x['compressed_dimension'] for x in table),'; probe',width,'; simple weight',weight)

if __name__=='__main__':
    import sys
    build('alphatensor_factorizations_f2.npz','at47_two_slice_'+('wide' if '--wide' in sys.argv else 'native'),weight2='--wide' in sys.argv)
