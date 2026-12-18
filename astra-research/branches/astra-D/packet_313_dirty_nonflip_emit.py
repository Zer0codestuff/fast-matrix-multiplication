"""One exact Z[1/3] 313 representative off original atom11 chart point."""
from fractions import Fraction as Q
from pathlib import Path
import json
from packet_313_dirty_nonflip_family import pull,sc,score
from audit_F_DPS201_punctured_strassen import rnorm
from verify_tensor import read,check

def main():
    H,A,nz=pull()
    s,T,*_=read(Path('FMM-D13-313-35-dirty-scheme.json'))
    V0=sc(A,Q(-4))
    assert score(V0)[0]==(11,0,11,11)
    S=T[:]
    for j,f in zip(H['support'],V0):
        w,p=rnorm(f)
        S[j]=(w,*p)
    assert sum(S[j]!=T[j] for j in range(len(T)))==11
    P=dict(format='fmm-terms-v1',shape=s,rank=313,ring='Z[1/3]',layout='trace',
           terms=[dict(weight=str(w),vectors=F) for w,*F in S])
    out=Path('FMM-D18-313-35-dirty-atom11-other-endpoint.json')
    out.write_text(json.dumps(P,separators=(',',':'))+'\n')
    shape,F,_,_,sha=read(out)
    D=check(shape,F,'Z[1/3]',Path.cwd()/'verify_u64.run')
    assert D['violations']==0
    Y=check(s,T,'Z[1/3]',Path.cwd()/'verify_u64.run')
    result=dict(normalized_shape=s,parameter=-4,source_sha=H['source_sha'],updated_sha=sha,
                replaced_indices=H['support'],before_additions=Y['naive_additions_total'],
                after_additions=D['naive_additions_total'],exact=D)
    Path('FMM-D18-313-35-dirty-atom11-other-endpoint-verification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result,flush=True)
if __name__=='__main__':main()
