#!/usr/bin/env python3
"""Verify the ambient orbit of all binary49 population endpoints."""
from pair49_shrink import *
import gzip
sys.path.insert(0,str(P))
from ambient_residual_symmetry import wordmap
F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();assert len(F)==4000
TT=[tuple(sorted(tuple(map(int,l.split())) for l in F[50*i+1:50*(i+1)])) for i in range(80)]
G=json.loads((P/'4x4x4_48_201_ambient_residual_symmetry.json').read_text())['ambient_symmetries_and_induced_maps']
base=TT[0];O={}
for r in range(3):
 for gi,op in enumerate(G):
    A=tuple(map(tuple,op['ambient']))
    def act(t):return tuple(wordmap(t[(i+r)%3],A[i],A[(i+1)%3]) for i in range(3))
    T=tuple(sorted(map(act,base)))
    assert xor_words(rank1(*x,shape) for x in T)==goal
    O.setdefault(T,[]).append((r,gi))
X=[O.get(S,[]) for S in TT]
R=[O.get(tuple(sorted(tuple(t[(j+r)%3] for j in range(3)) for t in base)),[]) for r in range(3)]
D=H.parent.parent.parent/'astra-D'
extra={}
for p in sorted(D.glob('4x4x4_49_DPS201_rational_curve_exceptional*_Q1.txt.gz')):
    F=gzip.open(p,'rt').read().splitlines();assert F[0]=='FMMQ1 4 4 4 49'
    T=[]
    for l in F[1:]:
        num,den,*s=map(int,l.split());assert den==1 and num%2
        k=0;z=[]
        for m in range(3):
            n=s[k];k+=1;v=0
            for i,a in zip(s[k:k+2*n:2],s[k+1:k+2*n:2]):
                if a&1:v|=1<<i
            z.append(v);k+=2*n
        assert all(z) and k==len(s);T.append(tuple(z))
    T=tuple(sorted(T));assert len(T)==49 and xor_words(rank1(*x,shape) for x in T)==goal
    extra[p.name]=O.get(T,[])
print('exceptional endpoints match',extra,flush=True)
print('orbit size',len(O),'population coverage',sum(bool(x) for x in X),'unrotated',sum(any(r==0 for r,i in x) for x in X),'rotated base',R,flush=True)
(H/'pair49_orbit_audit.json').write_text(json.dumps({'orbit':len(O),'coverage':X,'base_rotations':R,'exceptional_endpoints':extra},separators=(',',':'))+chr(10))
