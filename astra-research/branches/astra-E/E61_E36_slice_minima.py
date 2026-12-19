"""Look for robust extra substitution slices of the 7³ residual."""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
from flint import nmod_mat
from E55_shared_commutator_images import core,P
import numpy as np,json
T=np.array(core(),dtype=np.int64);N=7
p=Path(__file__).resolve().parent
def run():
 Y=defaultdict(list);d=Counter()
 for u in product((-1,0,1),repeat=7):
    if next((x for x in u if x),0)!=1:continue
    M=np.einsum('i,ijk->jk',u,T);r=nmod_mat(M.tolist(),P).rank();d[r]+=1
    if r<=3:Y[r].append(u)
 print('distribution',d,'count candidates',len(Y),flush=True)
 M=dict(distribution=dict(d),low=Y)
 (p/'E61-E36-residual-slice-minima.json').write_text(json.dumps(M,indent=2)+'\n')
if __name__=='__main__':run()
