"""Write normalized rank-one factors modulo the chosen good prime, no network."""
from pathlib import Path
import sys
from verify_tensor import read
p=int(sys.argv[1]) if len(sys.argv)>1 else 65521
S,T,_,_,sha=read(Path(sys.argv[3] if len(sys.argv)>3 else 'FMM-D13-313-35-dirty-scheme.json'))
dims=tuple(S[k]*S[(k+1)%3] for k in range(3))
out=[f'{p} {len(T)} '+' '.join(map(str,dims))]
for term in T:
    w,*Fs=term
    F0=[]
    for k,F in enumerate(Fs):
        v=[]
        for i,z in F:
            a=z%p if k<2 else ((z*w.numerator)*pow(w.denominator,-1,p))%p
            if a:v.extend((i,a))
        assert v
        F0.extend((len(v)//2,*v))
    out.append(' '.join(map(str,F0)))
Path(sys.argv[2] if len(sys.argv)>2 else 'packet_313_global_sparse_jacobian.in').write_text('\n'.join(out)+'\n')
print(dims,sha,p)
