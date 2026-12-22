"""Find new constructive targets from the first nonpeeling triples, not from already closed fronts."""
from pathlib import Path
import collections as co,itertools as it,json
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1765_paired_interface_exposure_oracle import inter
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def direct_groups(S,G):
 G=[tuple(J)for J in G]
 while True:
    joins=[];Q=[[list(pivots(S[i][h]for i in J).values())for h in range(3)]for J in G]
    for h in range(3):
       V=[(k,w)for k,L in enumerate(Q)for w in L[h]]
       _,D=dependencies([w for k,w in V])
       for d in D:
          J=sorted({V[k][0]for k in d})
          if len(J)>1:joins.append(J)
    if not joins:return G
    U=[{i}for i in range(len(G))]
    for J in joins:
       Z=set().union(*(U[i]for i in J))
       for i in Z:U[i]=Z
    W=sorted({tuple(sorted(x for i in Z for x in G[i]))for Z in U})
    assert len(W)<len(G);G=W
def main():
 S,I,E,V=frame()
 H=json.loads(Path('FMM-A1724-six-parameter-shared-contact-family-result.json').read_text())['hits']
 grp=[[i for j in (d,d+3)for i in H[j]]for d in range(3)]
 R=json.loads(Path('FMM-A1777-simultaneous-multi-pin-lift-result.json').read_text())[1]['cases']
 W=[]
 for X in R:
    if X['winner']:continue
    G=direct_groups(S,[*grp,*([i]for i in X['I'])])
    blocks=[]
    for J in G:
       if len(J)in (1,10)and (len(J)==1 or any(set(J)==set(U)for U in grp)):continue
       T,d=compact(tensor([S[i]for i in J]));C=commutator(T,d,len(J))
       W0=[koszul(T,d,h,1)for h in range(3)if d[h]>1]
       if len(J)<=15:W0.extend(koszul(T,d,h,2)for h in range(3)if d[h]>3)
       b=max([*d,C[0],*(r for r,z in W0)])
       blocks.append(dict(I=J,shape=d,wedge=W0,comm=C,lower=b))
    print(X['I'],list(map(len,G)),[(x['shape'],x['lower'])for x in blocks],flush=True)
    W.append(dict(E=X['I'],groups=G,blocks=blocks))
 with Path('FMM-A1814-triple-anchor-localization-result.json').open('x')as file:json.dump(W,file,indent=2)
if __name__=='__main__':main()
