#!/usr/bin/env python3
"""Read only local verified seeds; build a reproducible 320-dual slice certificate."""
from pathlib import Path
from hashlib import sha256
from random import Random
import sys,json,struct
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent.parent))
from lift_core import *
W=320
def main(n,mode=0,seed=7412027):
    if n in ('AT47','KM47'):
        fn='alphatensor_factorizations_f2.npz' if n=='AT47' else 'km47/km47_seed.npz'
        in_p=H.parent.parent/fn;shape,terms,goal=canonical_library(in_p)
    else:
        in_p=H.parent/n/'native_masks.json'
        A=json.loads(in_p.read_text());terms=A['terms'];shape=(16,16,16);goal=matmul_target((4,4,4))
    assert len(terms)==47 and xor_words(rank1(*x,shape) for x in terms)==goal
    R=residual(terms,shape,goal);J=list(jacobian(terms,shape));Q=BinaryQuotient.build(J,4096,R);d=len(Q.free)
    rng=Random(seed);rows=[rng.getrandbits(d) for _ in range(W)]
    dual=[Q.lift_dual(x) for x in rows]
    def sketch(x):return sum(((x&y).bit_count()%2)<<j for j,y in enumerate(rows))
    S=[sketch(x) for x in Q.q];rhs=sketch(Q.target)
    assert rhs and all(not xor_words(S[i] for i in bits(x)) for x in J) and rhs==xor_words(S[i] for i in bits(R))
    assert all(not ((z&x).bit_count()%2) for z in dual for x in J)
    assert rhs==sum(((z&R).bit_count()%2)<<j for j,z in enumerate(dual))
    a,b=(m for m in range(3) if m!=mode)
    def ix(i,j,k):
        A=[0]*3
        A[mode]=i;A[a]=j;A[b]=k
        return (A[0]*16+A[1])*16+A[2]
    packed=lambda x:x.to_bytes(W//8,'little')
    raw=struct.pack('<4sII',b'S1A1',W,mode)+packed(rhs)+b''.join(packed(S[ix(i,j,k)]) for i in range(16) for j in range(16) for k in range(16))
    stem=H/f'{n}_mode{mode}_{seed}'
    stem.with_suffix('.bin').write_bytes(raw)
    stem.with_suffix('.json').write_text(json.dumps({'binary_sha256':sha256(raw).hexdigest(),'input_sha256':sha256(in_p.read_bytes()).hexdigest(),'mode':mode,'seed':seed,'jacobian_rank':len(Q.basis),'carry_weight':R.bit_count(),'projection_width':W,'target':hex(rhs),'dual_functionals':[hex(x) for x in dual]},separators=(',',':'))+'\n')
    print(n,'mode',mode,'Jacobian rank',len(Q.basis),'carry weight',R.bit_count(),'projection width',W,flush=True)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 0,int(sys.argv[3]) if len(sys.argv)>3 else 7412027)
