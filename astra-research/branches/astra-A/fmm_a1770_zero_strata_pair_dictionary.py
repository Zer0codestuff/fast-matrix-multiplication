"""Check at zero allowed by A1724, and if necessary stratify zero patterns."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,json
from fmm_a1769_independent_full_six_factor_pencils import make_blocks,modout
def run():
 D=[]
 for h in range(3):
    K=make_blocks(h,False);R=[]
    for j in range(6):
       P,rz=modout([W for q,B in K.items()if q!=j for i,U in B for W in U.values()])
       vv=[rz(U.get(0,{}))for i,U in K[j]];r=len(modout(vv)[0]);R.append([j,r,len(vv)])
    print('zero in maximal quotient',h,R,flush=True)
    D.append(dict(axis=h,all_at_zero=R))
 with Path('FMM-A1770-zero-strata-pair-dictionary-result.json').open('x')as file:json.dump(D,file,indent=2)
if __name__=='__main__':run()
