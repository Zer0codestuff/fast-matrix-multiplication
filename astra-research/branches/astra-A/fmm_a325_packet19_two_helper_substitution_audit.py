"""Exact rank-additivity screen for every pair of slots appended outside the rigid nineteen-packet."""
from pathlib import Path
from itertools import combinations
import argparse,json,collections
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];P=Z['packet'];Q=[];E=[]
 for k in 'uvw':E.append(basis([bits(T[k][i]) for i in P]))
 S=[r for r in range(R) if r not in P];D={r:[red(J,bits(T[k][r])) for k,J in zip('uvw',E)] for r in S};K={r:sum(bool(v)for v in d)for r,d in D.items()};hist=collections.Counter();cases=[];hconditional=[];two_only=0
 for q,r in combinations(S,2):
    a0,b0=D[q],D[r];both=sum(bool(a and b and a!=b)for a,b in zip(a0,b0));
    q_after=sum(bool(a and a!=b)for a,b in zip(a0,b0));r_after=sum(bool(b and a!=b)for a,b in zip(a0,b0));
    if both>=2:hist['direct_pair_substitution']+=1;continue
    if (K[q]>=2 and r_after>=2)or(K[r]>=2 and q_after>=2):hist['sequential_additivity']+=1;continue
    x=dict(helpers=[q,r],old_extension_axes=[K[q],K[r]],pair_extension_axes=both,growth_when_last=[q_after,r_after],quotient_factors=[[hex(k) for k in a0],[hex(k) for k in b0]])
    if K[q]<2 and r_after>=2:hconditional.append(x);hist['depends_only_on_one_helper']+=1;continue
    if K[r]<2 and q_after>=2:hconditional.append(x);hist['depends_only_on_one_helper']+=1;continue
    hist['unresolved_joint']+=1;cases.append(x)
 print(dict(total=len(S)*(len(S)-1)//2,counts=hist,remaining_joint=cases,conditional_distinct_helper=[r for r,c in K.items() if c<2]),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],packet=P,examined=len(S)*(len(S)-1)//2,counts=hist,joint_cases=cases,conditional=hconditional,scope='Certified binary rank increase +2 for direct and sequential cases. Each direct case projects away two decomposition terms in one mode and both helpers in a second mode; both mode extensions have quotient rank two. Sequential cases apply single-helper criterion twice. Integers follow by reduction; no rational field claim.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
