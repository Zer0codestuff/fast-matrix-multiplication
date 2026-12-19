"""Independent modular rank replay for two-stage same-factor rebase rigidity."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict, Counter
from math import gcd
import json, argparse, numpy as np
from flint import nmod_mat

def modrank(v,p):
 return nmod_mat(v,p).rank()

def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('ledger',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.seed.read_bytes());T=[np.array(Z[q],dtype=np.int64) for q in 'uvw'];U=json.loads(a.ledger.read_bytes());R=Z['m'];P=1009;D=[]
 for X in U['orientations']:
    k,i=['uvw'.index(q) for q in X['axis']];j=3-k-i;S=defaultdict(list);sign=[]
    for r,v in enumerate(T[k]):
       h=next(int(c) for c in v if c);assert abs(h)==1;sign.append(h);S[tuple(h*v)].append(r)
    W=list(S);H=list(S.values());A=[[r.tolist() for r in T[i][B]] for B in H];directions={(tuple(s),tuple(t)) for s,t in X['channel_slots']}
    for B in A:assert modrank(B,P)==len(B)
    # The 0/1 rank prefilter uses a distinct small odd prime for arithmetic, and each true contact is explicitly covered.
    missed=[];checks=0
    for g,h in combinations(range(len(H)),2):
       B,C=A[g],A[h]
       if len(B)==len(C)==1:
          a0,next0=B[0],C[0];b0=next(q for q,r in enumerate(a0) if r)
          dep=any(next0) and all(a*next0[b0]==b*a0[b0] for a,b in zip(a0,next0))
       else:dep=modrank(B+C,P)<len(B)+len(C)
       if dep:
          checks+=1
          if (tuple(H[g]),tuple(H[h])) not in directions:missed.append((g,h))
    if missed:
       from flint import fmpq_mat
       missed=[(g,h) for g,h in missed if fmpq_mat(A[g]+A[h]).rank()<len(A[g])+len(A[h])]
    assert not missed
    # Compute each tensor product independently of sparse incremental elimination.
    A0=np.stack([np.outer(sign[r]*T[k][r],T[j][r]).ravel() for r in range(R)])
    B0=np.stack([np.outer(T[k][t[0]],T[j][r]).ravel() for s,t in X['channel_slots'] for r in s])
    Z0=np.vstack((A0,B0));z=modrank(Z0.tolist(),P);assert z==len(Z0)
    D.append(dict(orientation=X['axis'],rank_mod_prime=z,columns=len(Z0),contacts_covered=checks,quotient_cross_columns=len(B0),missed_exact_contacts=len(missed)))
    print(D[-1],flush=True)
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),ledger=str(a.ledger),prime=P,oriented_verification=D),q,indent=2);q.write('\n')
if __name__=='__main__':main()
