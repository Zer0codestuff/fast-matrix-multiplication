"""Enumerate all rank-one quotient fibers of the 9-slot compact core over F2."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json
from fmm_a1241_u5_one_external_direction import bitrank,reduce
def main():
    H=next(Z for Z in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if Z['index']==52)
    S=[sum((Q(c).numerator%2)<<(6*j+k)for (a,j,k),c in H['compact_tensor']if a==i)for i in range(7)]
    P=bitrank(S);assert len(P)==7
    G=co.defaultdict(list);native=[]
    for a,b in it.product(range(1,64),repeat=2):
        x=sum(b<<(6*j)for j in range(6)if a>>j&1);z=reduce(x,P)
        if z:G[z].append(x)
        else:native.append(x)
    C=co.Counter((len(D),len(bitrank(D+native)))for D in G.values())
    W=[(k,V)for k,V in G.items()if len(bitrank(V+native))>=8]
    print('native',len(native),len(bitrank(native)),'classes',len(G),'counts',C,'successful fibers',len(W),flush=True)
    with Path('FMM-A1321-rank8-one-plus-core-binary-census-result.json').open('x')as file:
        json.dump(dict(native=native,hist=[[list(k),v]for k,v in sorted(C.items())],winners=W),file);file.write('\n')
if __name__=='__main__':main()
