"""Look for reciprocal pole packets that might admit exact shortening."""
from pathlib import Path
import collections as co,itertools as it,json
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1724_six_parameter_shared_contact_family import make,eval as make_eval
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,outer
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1769_independent_full_six_factor_pencils import modout
def main():
 B,H=make();R=[]
 for z in range(1,7):
    for J in it.combinations(range(6),z):
       if z in (4,5):continue # seek small genuinely coupled target first
       I=[i for j in J for i in H[j]['I']];S=[B[i]for i in I]
       A0,d=compact(tensor(S));E=[]
       for a in range(3):
          U=co.defaultdict(dict);b,c=(a+1)%3,(a+2)%3
          for p,v in A0.items():U[p[a]][(p[b],p[c])]=v
          E.append(len(modout(U.values())[0]))
       k0=[];c0=[]
       if len(I)<=15:
          for a in range(3):
             if d[a]>1:k0.append(koszul(A0,d,a,1))
          c0=commutator(A0,d,len(I))
       if len(J)>=2:print(J,len(I),d,E,k0,c0,flush=True)
       R.append(dict(charts=J,I=I,shape=d,flatten=E,wedge=k0,commutator=c0))
 with Path('FMM-A1773-boundary-pair-physical-ranks-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
