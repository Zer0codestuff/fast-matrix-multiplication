"""Simultaneous affine completion flags, not independent quotient pin charges."""
from pathlib import Path
import itertools as it,json,time,random,collections as co
import sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1747_small_core_pin_routes import cv,sets,fq
from fmm_a1751_adapted_kernel_small_core_affine_minors import forms
from fmm_a1748_small_core_affine_schur_probes import probe,clean
from fmm_a1749_symbolic_koszul_after_clean_pins import elim,build,convert
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
def main():
 t0=time.monotonic();rr=random.Random(1784);R=[]
 S,_,_,_=frame()
 P=json.loads(Path('FMM-A1792-projected-nine-exact-pin-quotient-result.json').read_text());A0=json.loads(Path('FMM-A1788-independent-six-two-anchor-checks-result.json').read_text())['forms']
 for X,A in zip(P,A0):
    from fractions import Fraction as Q
    from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
    h=A['axis'];a={i:Q(q)for i,q in enumerate(A['within_a'])if Q(q)}
    Z0=pivots([a]);I=X['full_I']
    U=[[residue(v,Z0)if k==h else v for k,v in enumerate(S[i])]for i in I]
    T,d=compact(tensor([F for F in U if all(F)]))
    V=[dict(h=p['h'],f=cv(p['f']),paired=[cv(u)if u is not None else None for u in p['paired']])for p in X['pins']]
    L=[]
    for J0 in sets(V):
       J=[V[i]for i in J0]
       # All cross-read vanishing in both directions. Each chart then has
       # the same independently-variable remaining free factors.
       if any(q['h']!=p['h'] and q['f'].dot(p['paired'][q['h']]) for p in J for q in J):continue
       L.append(J0)
    H=None;tally=co.Counter()
    for J0 in L[:12]:
       J=[V[i]for i in J0];n=len(J);k=9-n
       for ord0 in range(3):
          if time.monotonic()>t0+88:break
          O=[list(range(n))for h in range(3)]
          if ord0:
             for z in O:rr.shuffle(z)
          F,G,Y,x,vs=forms(T,d,J,O);tally['chart']+=1
          Z,eq,meta=probe(F,G,Y,k)
          if Z:H=dict(pins=J0,orders=O,k=k,shape=x,schur=Z);break
          L0=clean(eq,vs)
          if L0['status']=='contradiction':
             H=dict(pins=J0,orders=O,k=k,shape=x,linear_contradiction=True);break
          W=[Z.subs(L0['sub'],simultaneous=True)for Z in G]
          Lin=dict.fromkeys(L0['variables'],0)
          for h in range(3):
             if fq(W[h].subs(Lin)).rank()<=k:continue
             R0=elim(W[h],k+1)
             if R0:
                H=dict(pins=J0,orders=O,k=k,shape=x,flatten=dict(h=h,**R0),linear=len(L0['sub']));break
          if H:break
          if ord0:continue
          T0=convert(W[0],x);T1={j:v.subs(Lin)for j,v in T0.items()}
          for h in range(3):
             groups=list(it.combinations(range(x[h]),3));rr.shuffle(groups)
             for ids in groups[:6]:
                G0=[list(map(int,z))for z in sp.eye(x[h])[ids,:].tolist()]
                if fq(build(T1,x,h,G0)).rank()<=2*k:continue
                tally['wedge']+=1;tt=elim(build(T0,x,h,G0),2*k+1)
                if tt:H=dict(pins=J0,orders=O,k=k,shape=x,koszul=dict(h=h,projection=G0,**tt),linear=len(L0['sub']));break
             if H:break
       if H or time.monotonic()>t0+88:break
    print(X['I'],'certificate',H,'counts',dict(tally),'compatible',len(L),flush=True)
    R.append(dict(I=X['I'],full_I=I,certificate=H,compatible=L,tally=tally))
    if time.monotonic()>t0+88:break
 with Path('FMM-A1794-projected-nine-exact-affine-completions-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
