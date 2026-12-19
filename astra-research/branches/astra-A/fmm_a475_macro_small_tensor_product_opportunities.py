"""Locate the smallest local core packets whose tensor product with D4 can beat flattening."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict,Counter
import argparse,json
from fmm_a396_coset_packet_koszul import compact
from fmm_a384_dyad_dictionary_bruteforce_audit import pos,add

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--max',type=int,default=8);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=Z['cores'][3]['canonical_slots'];freq=Counter();R=[]
 for n in range(2,a.max+1):
  for ids in combinations(range(len(T)),n):
   X=[T[i]for i in ids];C=[compact([z[i]for z in X])for i in range(3)];D=[d for d,_ in C];
   if max(D[0],D[2])>=n or 3*D[1]>=4*n:continue
   rank=[];E=[]
   for i in range(3):
    j=(i+1)%3;k=(i+2)%3;A=[0]*D[i];
    for x,y,z in zip(C[i][1],C[j][1],C[k][1]):
     dy=sum(z<<(q*D[k])for q in pos(y));
     for q in pos(x):A[q]^=dy
    H={}
    for x in A:add(H,x,0)
    rank.append(len(H));E.append(A)
   if max(rank[0],rank[2])>=n or rank[1]*3>=4*n:continue
   k0=tuple(rank);freq[n,k0]+=1
   if n<=5 or len(R)<70:R.append(dict(slots=ids,term_count=n,modal_ranks=rank,UWV=[C[j][1]for j in range(3)],macro_baseline=4*n,flattening_lower=max(4*rank[0],3*rank[1],4*rank[2]),mode_slice_matrices=[list(map(hex,A))for A in E]))
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),max_size=a.max,profiles=[dict(terms=n,shape=k,count=v)for(n,k),v in sorted(freq.items())],samples=R,scope='Only packets whose D4 tensor product has all ordinary flattening ranks strictly below 4k. Every original packet is individually rank-minimal as a subpacket of the known rank15 core. These are targets, not rank savings.'),f,indent=2);f.write('\n')
 print(dict(profiles=list(freq.items())[:25],total=sum(freq.values()),samples=len(R)),flush=True)
if __name__=='__main__':main()
