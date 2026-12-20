"""Truncated Hilbert quotient from saturated Koszul pair equations."""
from pathlib import Path
from itertools import combinations_with_replacement
from flint import nmod_mat
import numpy as np
import sys,time,json
def run(l,w,p):
    fname=f'B-E35-CROWN{l}'+(f'-WEIGHT{w}'if w else '')+f'-SATURATED-QUADRICS-p{p}.json'
    J=json.loads(Path(fname).read_bytes());Q=np.asarray(J['quadrics'],dtype=np.int64);n=J['N'];A=list(combinations_with_replacement(range(n),2));B=list(combinations_with_replacement(range(n),3));P={u:i for i,u in enumerate(B)}
    R=np.zeros((len(Q)*n,len(B)),dtype=np.int64)
    for k in range(n):
        co=[P[tuple(sorted((*u,k)))]for u in A]
        R[k*len(Q):(k+1)*len(Q),co]=Q
    r=nmod_mat(R.tolist(),p).rank()
    S=dict(l=l,p=p,weight=w,quadratic_constraints=len(Q),cubic_variables=len(B),multiplied_rows=R.shape[0],degree3_ideal_rank=r,degree3_quotient_dim=len(B)-r)
    print(S,flush=True)
    Path(f'B-E35-CROWN{l}-WEIGHT{w}-SATURATED-HILBERT3.json').write_text(json.dumps(S,indent=2)+chr(10))
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])if len(sys.argv)>3 else 65521)
