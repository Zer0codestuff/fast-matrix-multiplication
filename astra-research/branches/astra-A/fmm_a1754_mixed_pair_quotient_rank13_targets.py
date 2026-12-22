"""Finite exact clean-pin projection search for six reciprocal width-13 targets.
All quotient tensor coordinates are rational; modular bounds are only lower bounds."""
from pathlib import Path
import itertools as it,json,random,time,collections as co,math
from fractions import Fraction
import sympy as sp
from flint import nmod_mat as FM
from fmm_a1747_small_core_pin_routes import cv,sets
from fmm_a1738_new_10cubed_two_flag_clean_pins import apply,mat
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
P=1009
def value(q):return int(q.p)*pow(int(q.q),-1,P)%P if isinstance(q,sp.Rational) else q.numerator*pow(q.denominator,-1,P)%P
def flat(X,d,h):
 u,v=(h+1)%3,(h+2)%3
 M=FM(d[h],d[u]*d[v],P)
 for a,b in X.items():M[a[h],a[u]*d[v]+a[v]]=value(b)
 return M.rank()
def run():
 rr=random.Random(1754);t0=time.monotonic()
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 H=json.loads(Path('FMM-A1746-new-small-core-rankone-pin-catalogue-result.json').read_text())
 R=[]
 for g in H:
    I=g['I'];n=len(I)
    if n!=13:continue
    T,d=compact(tensor([S[i]for i in I]));V=[dict(h=p['h'],f=cv(p['f']),paired=[cv(u)if u is not None else None for u in p['paired']])for p in g['pins']]
    G=sets(V);seen=set();O=co.Counter();winner=None;fixtures=[]
    for J in G:
       if time.monotonic()-t0>104:break
       r=n-len(J);P0=[V[i]for i in J]
       for ms in it.product(*(tuple(h for h in range(3)if h!=q['h'])for q in P0)):
          W=[]
          for h in range(3):
             U=[v['paired'][h]for j,v in enumerate(P0)if ms[j]==h]
             F=sp.Matrix.hstack(*U).T if U else sp.zeros(0,d[h])
             Y=F.rref()[0];A=tuple(map(tuple,Y[:F.rank(),:].tolist()))
             W.append(A)
          C=tuple(W)
          if (len(J),C)in seen:continue
          seen.add((len(J),C));X=T.copy();dd=[]
          for h in range(3):
             U=sp.Matrix(C[h])if C[h]else sp.zeros(0,d[h])
             B=sp.Matrix.hstack(*U.nullspace()).T
             dd.append(B.rows)
             X=apply(X,h,B)
          if not X:continue
          z=max(flat(X,dd,h)for h in range(3));O[(len(J),z)]+=1
          if z>=r:
             winner=dict(pins=J,modes=ms,proof='flattening',lower=z,shape=dd);break
          # Put the most interesting low-gap cases first; bound later exact evaluations.
          if z>=r-3 and len(J)>=3:fixtures.append((len(J),z,J,ms,X))
       if winner:break
    # Quotients of similar shape are cheap; prioritize highest simple lower and largest charge.
    if not winner:
       fixtures.sort(key=lambda W:(-(W[0]+W[1]),-W[0],sum(1 for _ in W[4])))
       U=0;C0=set()
       for w,z,J,ms,X in fixtures:
          R0,dd=compact(X);C1=tuple(sorted(R0.items()))
          if (w,C1) in C0:continue
          C0.add((w,C1));r=n-w
          s,Q=commutator(R0,dd,r);tt=None
          if s<r:
             for h in range(3):
                if dd[h]<2:continue
                k,nn=koszul(R0,dd,h,1)
                if k>s:s=k;tt=[h,nn]
                if s>=r:break
          if s>=r:
             winner=dict(pins=J,modes=ms,proof='commutator / Koszul',lower=s,shape=dd,comm=Q,koszul=tt)
             break
          U+=1
          if U>=35 or time.monotonic()-t0>106:break
    print(I,'winner',winner,'candidates',len(seen),'sec',round(time.monotonic()-t0,1),flush=True)
    R.append(dict(I=I,winner=winner,shapes=[[a,b]for a,b in sorted(O.items())]))
    if time.monotonic()-t0>110:break
 with Path('FMM-A1754-mixed-pair-quotient-rank13-targets-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':run()
