"""Verification-only (no collision search), in Q(t)[Laurent 11]."""
from pathlib import Path
import itertools as it,gzip,json
from functools import lru_cache
from fmm_a1264_independent_portal_unit_minor_verifier import input_banks,mm,aa,invert
@lru_cache(None)
def verify_unit(e,v,mode):
    invert({e:v},mode)
def main():
    H=json.load(gzip.open('FMM-A1265-portal12-ray-contact-supergraphs.json.gz','rt'))
    G={(z['mode'],z['axis']):z for z in json.loads(Path('FMM-A1266-universal-same-bank-grid-pivots-result.json').read_text())}
    for mode,c in [('zero',0),('one',1),('ord',None)]:
        F=input_banks(c)
        for h in range(3):
            Z=next(K['data']for K in H if K['mode']==mode and K['axis']==h)
            pairs=set()
            for i,j,a,b in Z['excluded']:
                assert 0<=i<j<153 and a!=b and (i,j)not in pairs;pairs.add((i,j))
                A,B=F[i][h],F[j][h]
                V=mm(A.get(a,{}),B.get(b,{}))
                aa(V,mm(A.get(b,{}),B.get(a,{})),-1)
                assert len(V)==1,(i,j,a,b,V)
                ((e,v),)=V.items()
                verify_unit(e,v,mode)
            P=set(it.combinations(range(153),2))-pairs
            assert P==set(map(tuple,Z['possible']))
            col={i:k for k,L in enumerate(Z['classes'])for i in L}
            assert len(col)==153 and sum(map(len,Z['classes']))==153 and all(col[i]==col[j]for i,j in P)
            assert G[mode,h]['grids']==[[i,j]for B in Z['classes']for i,j in it.product(B,repeat=2)]
            print(mode,h,len(pairs),len(P),len(G[mode,h]['grids']),flush=True)
if __name__=='__main__':main()
