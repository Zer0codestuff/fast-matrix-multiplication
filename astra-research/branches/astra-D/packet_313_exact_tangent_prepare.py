from pathlib import Path
from verify_tensor import read
s,T,_,_,h=read(Path('FMM-D13-313-35-dirty-scheme.json'))
dims=(s[0]*s[1],s[1]*s[2],s[2]*s[0])
U=[f'{len(T)} '+' '.join(map(str,dims))]
for w,*r in T:
    S=[]
    for k,F in enumerate(r):
        Z=[(i,w*v*9 if k==2 else v) for i,v in F]
        assert all(Q.denominator==1 for i,Q in Z)
        S.extend((len(Z),*[a for i,q in Z for a in (i,int(q))]))
    U.append(' '.join(map(str,S)))
Path('packet_313_exact_tangent_reference.in').write_text('\n'.join(U)+'\n')
