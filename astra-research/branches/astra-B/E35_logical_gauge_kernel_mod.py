"""Scout exact linear invariances of the E35 virtual logical-factor chart.

Each variable adds to one independently addressable Y_b(i,j) in C.
All weighted sums are coherently recomputed, with A/B fixed. Random
finite-field contractions only select independent rows; any candidate
kernel still needs full rational coefficient replay.
"""
from pathlib import Path
from itertools import product
import sys,json,time
from fractions import Fraction as F
import numpy as np
from flint import nmod_mat
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace
from complete_fmm_crop import rows


def data(d,full):
 n=2*d+1;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));U=raw_module(n,False);keys=tuple(product(range(4),range(d+int(full)),range(d+int(full))));m=len(keys);H={key:((i,1),)for i,key in enumerate(keys)}
 A,B=[build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False)for k in (0,1)]
 C=build_map(n,2,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,ghost=(m,H,'coherent'),free_gamma=True)
 assert len(A[1])==len(B[1])==len(C[1]);return tuple(S),keys,A,B,C


def unpack_mod(T,O,P,q,seed):
 rng=np.random.default_rng(seed);U=[np.zeros(q,dtype=np.int64),*rng.integers(0,P,size=(T.n,q),dtype=np.int64)]
 def get(k):return U[k]if k>=0 else -U[-k]
 for p,i,j in T.code[T.n+1:]:
    z=get(i)+(get(j)) if p=='A'else get(i)*(F(j).numerator*pow(F(j).denominator,-1,P)%P)
    U.append(z%P)
 return np.array([get(i)for i in O],dtype=np.int64)%P

def run(d,full,P=65521,export=True):
 t0=time.monotonic();S,keys,A,B,C=data(d,full);m=len(keys);T,O=C;G=rows(T);n0=S[2]*S[0];r=len(O);D=np.zeros((r,m+1),np.int64)
 for i,o in enumerate(O):
    for j,w in G(o).items():
        if j>=n0:D[i,j-n0]=w.numerator*pow(w.denominator,-1,P)%P
 q=max(64,m+40);x=unpack_mod(*A,P,q,1201831);y=unpack_mod(*B,P,q,1178121);Z=(D.T@((x*y)%P)).T%P
 K=nmod_mat(Z.tolist(),P);rank=int(K.rank());H,t=K.nullspace();assert t==m+1-rank
 W=[[int(H[i,j]) for i in range(m+1)]for j in range(t)];assert all(not np.any((Z@np.array(r,dtype=np.int64))%P)for r in W)
 out=dict(d=d,shape=S,complete_logical_indices=full,columns=m+1,probes=q,rank_lower=rank,nullity_upper=t,sample_kernel=W,gamma_column=m,modulus=P,seconds=time.monotonic()-t0,
    scope='rank lower bound from linear input contractions modulo prime; sample nullspace is not claimed exact until full derivative replay')
 if export:Path(f'B-E35-LOGICAL-GAUGE-KERNEL-d{d}-{int(full)}-p{P}.json').write_text(json.dumps(out,indent=2)+'\n')
 print({k:v if k!='sample_kernel'else [(sum(1 for x in z if x),tuple(i for i,x in enumerate(z)if x)[:12])for z in v[:15]]for k,v in out.items()},flush=True)
 return out
if __name__=='__main__':run(int(sys.argv[1]),'--full' in sys.argv,int(sys.argv[2])if len(sys.argv)>2 and sys.argv[2].isdigit()else 65521)
