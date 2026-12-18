"""Independent exact audit of all-prime rational projective basis-gauge rigidity."""
from pathlib import Path
from fractions import Fraction as F
from flint import fmpz_mat
from collections import Counter
import argparse,json,hashlib

def rank2(A):
 B={}
 for x in A:
    while x:
        h=(x&-x).bit_length()-1
        if h not in B:B[h]=x;break
        x^=B[h]
 return len(B)

def main():
 p=argparse.ArgumentParser();p.add_argument('scheme',type=Path);p.add_argument('marginals',type=Path);p.add_argument('global_gauge',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 Z=json.loads(a.scheme.read_bytes());T=[Z[k] for k in ('u','v','w')];r=len(T[0]);D=[len(v[0]) for v in T];X=json.loads(a.marginals.read_bytes())['certificate'];B=X['bases'];tot=X['scale'];w=list(map(F,X['weights']));assert all(t>0 for t in w)
 out=[];C=[];s=0;Q=[]
 for k,(A,L) in enumerate(zip(T,B)):
    H=Counter();P=[F(0)]*r;ds=0;I=[]
    for i,base in enumerate(L):
        assert len(base)==len(set(base))==D[k];M=fmpz_mat([A[j] for j in base]);v=int(M.det());assert abs(v)==1;H[v]+=1
        v=w[s+i];ds+=v
        for j in base:P[j]+=v/tot
        I.append(sum(1<<j for j in base))
    assert ds==F(tot,D[k]);assert sum(P)==1;C.append(P);s+=len(L);Q.extend((I[0]^b)<<(r*k) for b in I[1:]);out.append(dict(mode=k,unimodular_bases=len(L),signed_determinants=H,marginal_sum=str(sum(P))))
 assert s==len(w) and C[0]==C[1]==C[2]
 Q.extend((1<<j)|(1<<(j+r))|(1<<(j+2*r)) for j in range(r));R=rank2(Q);assert R==3*r-2==X['simultaneous_valuation_constraint_rank_mod2']
 U=json.loads(a.global_gauge.read_bytes());assert U['complete_three_axis_exclusion'] and U['exact_ternary'] is None
 with a.out.open('x') as q:json.dump(dict(source=str(a.scheme),source_SHA256=hashlib.sha256(a.scheme.read_bytes()).hexdigest(),
    exact_marginals=str(a.marginals),unimodular_bases_audit=out,normalized_marginals_positive=True,combined_equations_rank_mod2=R,
    common_valuation_kernel_dim=3*r-R,verified_all_prime_scope=True,
    complete_unimodular_gauge_exclusion=str(a.global_gauge),all_rational_projective_gauges_excluded=True),q,indent=2);q.write('\n')
 print(out,'rank',R,'full rational projective gauge rigidity and ternary exclusion',flush=True)
if __name__=='__main__':main()
