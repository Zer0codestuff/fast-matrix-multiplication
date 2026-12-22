"""Remaining exact Newton cone at the removable center +1."""
from collections import Counter
import json
from pathlib import Path
from fmm_a1250_centered_toric_denominator_and_zero_cones import constraints,search
def main():
    U,E,M=constraints(1);H={}
    targets=[{i:s}for i in range(12)if i!=6 for s in (-1,1)]
    targets += [{12+i:s,12+i-i%6:-s}for i in range(18)if i%6 for s in (-1,1)]
    for v in targets:
        k,R=search(E,M,v)
        H[str(v)]=dict(kind=k,certificate=([[U[i],str(t)]for i,t in R]if k=='dual' else list(map(str,R))))
        if k=='primal':print(v,k,list(map(str,R[:30])),flush=True)
    print(Counter(x['kind']for x in H.values()),flush=True)
    with Path('FMM-A1252-center-plus-one-complete-cone-result.json').open('x')as file:
        json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
