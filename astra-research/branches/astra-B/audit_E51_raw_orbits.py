"""Check exact equivariance of the emitted primitive E51 Γ-pivot factors."""
from pathlib import Path
from sys import argv
from math import gcd
from fractions import Fraction as F
import gzip,json,sys
from E37_odd_deleted_row_fill import tkey
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from merge_weighted_pairs_exact import load,read

def run(path,K):
    with gzip.open(path,'rt')as f:S,n=load(f);T=[read(l)for l in f]
    d=(max(S)-1)//2;D=d;L=d-1;rem={d+i for i in K};J=[list(j for j in range(2*d)if j not in rem),list(range(2*d+1)),list(range(2*d+1))];assert list(map(len,J))==list(S)
    Z=json.loads(path.with_name(path.name.removesuffix('.txt.gz')+'-tags.json').read_text());Z=list(map(tkey,Z));I={V:i for i,V in enumerate(Z)};assert len(I)==len(Z)==n
    names=[i for i in range(d) if i not in (0,1,2,L,*K)];probes=[];checks=0
    for to in (names[1::-1]+names[2:],names[1:]+names[:1]):
        q=dict(zip(names,to));idx=[]
        for U in J:
            R={h:i for i,h in enumerate(U)}
            idx.append([R[d*(h//d)+q.get(h%d,h%d)] if h<2*d else i for i,h in enumerate(U)])
        for i,(tag,V,b) in enumerate(Z):
            U=tkey((tag,tuple(q.get(j,j) for j in V),b));assert U in I,(Z[i],U)
            w,H=T[i];z,Q=T[I[U]];assert w==z
            for u in range(3):
                v=(u+1)%3;tmp=tuple(sorted((idx[u][k//S[v]]*S[v]+idx[v][k%S[v]],c)for k,c in H[u]));assert tmp==Q[u],(q,Z[i],U,u,tmp[:5],Q[u][:5]);checks+=1
        probes.append(q)
    R=dict(shape=S,archive=path.name,exact_primitive_factor_permutation_checks=checks,fixed=[0,1,2,L,D,*K],ordinary=names,generators=probes,checked_weights=n*len(probes),scope='symmetry of this exact lifted basis, checked on generators')
    dest=HERE/f'B-E51-RAW-ORBITS-{path.name.removesuffix(".txt.gz")}.json';dest.write_text(json.dumps(R,indent=2)+'\n');print(R,flush=True)
if __name__=='__main__':run(Path(argv[1]),tuple(map(int,argv[2].split(','))))
