"""Look for a rank-nine quotient formula then test simultaneous pin lift."""
from pathlib import Path
import collections as co,itertools as it, time,json,random
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1772_simultaneous_pole_residue_packets import decode
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten,canon
from fmm_a1445_exact_finite_flip_breakpoints import find_parameters,contact_parameters
from fmm_a1371_realize_connected_contact_cascade import flip
from fmm_a1373_bridge_local_flip_beam import factor_key
def search(T,limit):
 target=tensor(T);D=shorten(T);R=[D];out=[];seen=set();C=co.Counter()
 if len(D)<=9:out.append(D)
 for depth in range(4):
    T0=[]
    for S in R:
       if time.monotonic()>limit:break
       groups=co.defaultdict(list)
       for i,F in enumerate(S):
          for h,W in enumerate(F):groups[h,m.ray(W)].append(i)
       banks=[m.paired(S,h)for h in range(3)]
       for (h,w),J in groups.items():
          for i,j in it.permutations(J,2):
             if time.monotonic()>limit:break
             D0,gen=find_parameters(S,h,i,j,banks);R0=contact_parameters(S,h,i,j);C['pencils']+=1
             for t in (set(D0)|set(R0)|{Q(1),Q(-1)}):
                F0,F1=flip(S[i],S[j],h,t)
                X=[F0 if k==i else F1 if k==j else F for k,F in enumerate(S)]
                X=shorten([F for F in X if all(F)])
                W=factor_key(X)
                if W in seen:continue
                seen.add(W)
                if len(X)<=9:
                   assert tensor(X)==target
                   out.append(X)
                   if len(out)>=10:return out,C
                T0.append((len(X),-len(R0.get(t,())),X))
    T0.sort(key=lambda t:t[:2]);R=[W for a,b,W in T0[:10]]
    if not R or time.monotonic()>limit:break
 return out,C
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1778-six-exterior-pairs-projection-geometry-result.json').read_text())
 H=json.loads(Path('FMM-A1724-six-parameter-shared-contact-family-result.json').read_text())['hits'];t0=time.monotonic()
 O=[]
 for X in E:
    j=X['component_support'].index(True);J=[i for k in (j,j+3)for i in H[k]]
    h=X['projected_axis'];a=decode(X['lost']);p=pivots([a])
    N=[[residue(U,p)if k==h else U.copy()for k,U in enumerate(S[i])]for i in J]
    N=[F for F in N if all(F)]
    Y,C=search(N,min(time.monotonic()+14,t0+72))
    print(X['I'],'found quotient9',len(Y),dict(C),flush=True)
    for k,W in enumerate(Y):
       U=[[[[i,str(q)]for i,q in V.items()]for V in F]for F in W]
       O.append(dict(I=X['I'],h=h,data=U,projected_lost=X['lost'],r=len(W)))
    if time.monotonic()>t0+72:break
 with Path('FMM-A1786-constructive-ranknine-quotient-lift-result.json').open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
