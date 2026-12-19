"""Finite witness search: reconstruct each output-line quotient using every available inherited dyad."""
from pathlib import Path
from itertools import product
import argparse,json,collections
from fmm_a500_exact_macro_grade_dictionary_cover import bx,coordinates,xor
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix
from fmm_a486_macro_native_bridge_overlap_algebra import quotient
from fmm_a502_verify_and_lift_escape8_ternary import kron

def word(u,w,d):return sum(u<<(d*j)for j in ix(w))
def fit(S,D,k):
 i,j=[x for x in range(3)if x!=k];B,N=bx([word(t[i],t[j],D[i])for t in S]);r=len(B)
 if r>13:return r,None
 v=[]
 for p in range(D[k]):
  t=coordinates(xor(word(x[i],x[j],D[i])for x in S if x[k]>>p&1),B);assert t is not None;v.append(t)
 Q=[tuple(sum(((t>>q)&1)<<p for p,t in enumerate(v))if j0==k else x[j0]for j0 in range(3))for q,x in enumerate(S)];Q=[t for t in Q if all(t)];assert len(Q)<=13 and kron(Q)==kron(S)
 return r,Q
def main():
 P=argparse.ArgumentParser();P.add_argument('family',type=Path);P.add_argument('out',type=Path);P.add_argument('--extra',nargs='*',type=Path);a=P.parse_args();d=json.loads(a.family.read_text());L=[q['scheme']for q in d['solutions']]
 for p in a.extra or []:L.append(json.loads(p.read_text())['binary'])
 R=[];H=collections.Counter();best={}
 for z,S in enumerate(L):
  A=collections.Counter(v for u,v,w in S)
  for e in range(1,512):
   Q=[(u,quotient(v,e),w)for u,v,w in S];Q=[t for t in Q if all(t)];m0=len(Q)
   a0,B=fit(Q,[6,8,6],0);a1,C=fit(Q,[6,8,6],2);H[m0,a0,a1]+=1
   r=min(a0,a1);er=rank([(e>>(3*j))&7 for j in range(3)])
   if er not in best or r<best[er]:print(z,e,er,m0,a0,a1,flush=True);best[er]=r
   if B or C:
    R.append(dict(seed=z,E=e,output_rank=er,base_slots=m0,projected_pair_ranks=[a0,a1],scheme=B or C,raw=S))
    break
 with a.out.open('x')as fp:json.dump(dict(source=str(a.family),extras=[str(x)for x in a.extra or []],seeds=len(L),best=best,counts=[[*k,v]for k,v in sorted(H.items())],witnesses=R,scope='Every line in each listed binary seed, both inherited pair axes after projection, exactly recovers any ≤13 witness via pair span. A negative is only a fact about this finite list and inherited dyads.'),fp,indent=2);fp.write('\n')
 print('done',len(L),sum(H.values()),best,len(R),flush=True)
if __name__=='__main__':main()
