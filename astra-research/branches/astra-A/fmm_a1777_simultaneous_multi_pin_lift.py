"""Simultaneous rank-one substitutions on the A1776 stopping sets.
Different read axes use disjoint targets; projection uses actual vectors."""
from pathlib import Path
import collections as co,itertools as it,json
import fmm_a1237_portal_native_shears as m
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1769_independent_full_six_factor_pencils import modout
def main():
 S,I,E,V=frame()
 H=json.loads(Path('FMM-A1724-six-parameter-shared-contact-family-result.json').read_text())['hits']
 grp=[[i for j in (d,d+3)for i in H[j]]for d in range(3)]
 R=json.loads(Path('FMM-A1776-external-anchor-stopping-sets-result.json').read_text())['tally']
 O=[];core=[pivots(S[i][h]for i in I)for h in range(3)]
 def modified_rank(kill):
    # Quotient maps transport actual kernel back to affected summands. A disjoint surviving
    # aggregate can be charged by BPR only after its shape/rank checks.
    Q=[pivots(W)for W in kill]
    T=[(j,[[residue(S[i][h],Q[h])for h in range(3)]for i in J])for j,J in enumerate(grp)]
    Z=[(j,V,[list(pivots(F[h]for F in V).values())for h in range(3)])for j,V in T]
    Wx=[len(pivots(U for j,V,W in Z for U in W[h]))for h in range(3)]
    d=tuple(sum(len(W[h])for j,V,W in Z)for h in range(3))
    if tuple(Wx)!=d:return None
    C=[]
    for j,V,W in Z:
       J,dd=compact(tensor([F for F in V if all(F)]))
       if not J:return None
       a=max(dd)
       if dd==tuple(len(pivots(S[i][h]for i in grp[j]))for h in range(3)):
          lb=10
       else:
          if a<8:return None # cannot use <=largest+2 BPR at rank10 here
          lb=max([a]+[koszul(J,dd,h,1)[0]for h in range(3)if dd[h]>1])
          if lb<10:lb=max(lb,commutator(J,dd,10)[0])
       if lb<10:return None
       C.append(dd)
    return C
 for chunk in R:
    cases=[]
    for J,mask in chunk['sets']:
       count=len(J);levels=co.Counter();winner=None
       for read in it.product(*(tuple(h for h in range(3)if not mask[h]&(1<<i))for i in range(count))):
          # Each external term's read is a coloop; its read form annihilates
          # every other original external factor on that physical axis.
          for layer in it.product(*(tuple(h for h in range(3)if h!=read[i])for i in range(count))):
             W=[[S[i][h]for j,i in enumerate(J)if layer[j]==h]for h in range(3)]
             defect=[len(pivots(W[h]))-len(pivots(residue(v,core[h])for v in W[h]))for h in range(3)]
             levels[sum(defect)]+=1
             if not sum(defect):
                winner=dict(read=read,kill=layer,rank=30+count,mode='injective');break
             if sum(defect)==1:
                lb=modified_rank(W)
                if lb:
                   winner=dict(read=read,kill=layer,rank=30+count,mode='strong projected rank',core_dims=lb);break
          if winner:break
       cases.append(dict(I=J,noncoloop=mask,winner=winner,losses=dict(levels)))
    print('k',chunk['k'],'total',len(cases),'wins',sum(q['winner']is not None for q in cases),[(q['I'],q['losses'])for q in cases if not q['winner']][:35],flush=True)
    O.append(dict(k=chunk['k'],cases=cases))
 with Path('FMM-A1777-simultaneous-multi-pin-lift-result.json').open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
