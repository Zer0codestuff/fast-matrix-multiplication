"""Exact simultaneous rank-one pin/quotient pilot on the six 12-product candidates."""
from pathlib import Path
import collections as co,itertools as it,time,json,random
import sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1746_new_small_core_rankone_pin_catalogue import pin
from fmm_a1747_small_core_pin_routes import cv,echelon,fq
from fmm_a1738_new_10cubed_two_flag_clean_pins import apply
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
def subsets(V,maxn):
 E=[[V[i]['h']==V[j]['h']or not V[j]['f'].dot(V[i]['paired'][V[j]['h']])for j in range(len(V))]for i in range(len(V))]
 for n in range(maxn,0,-1):
    for J in it.combinations(range(len(V)),n):
       G=[[i for i in J if V[i]['h']==h]for h in range(3)]
       if not any(all(E[i][j]for a,b in it.combinations(H,2)for i in G[a]for j in G[b])for H in it.permutations(range(3))):continue
       if any(L and sp.Matrix.hstack(*(V[i]['f']for i in L)).rank()!=len(L)for L in G):continue
       yield J
def main():
 S,_,_,_=frame();O=[];limit=time.monotonic()+80
 P=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text())
 for X in P:
    from fmm_a1833_exceptional_near_pencil_wedge_restrictions import get
    U,Z=get(X,S);I=X['near']
    Y,dd=compact(tensor([F for F in U+Z if all(F)]));V0=[U for h in range(3)for U in pin(Y,dd,h)]
    V=[dict(h=p['h'],f=cv(p['f']),paired=[cv(u)if u is not None else None for u in p['paired']])for p in V0]
    print(X['exterior'],'pins',dict(co.Counter(U['h']for U in V)),flush=True)
    if len(V)>20:
       V=V[:20];V0=V0[:20] # bounded search, not exclusion of all pin routes
    seen=set();res=None;guesses=[];C=co.Counter()
    for J in subsets(V,min(6,len(V))):
       if time.monotonic()>limit:break
       R=[V[j]for j in J];r=len(J);k=10-r
       if k<=0:break
       for choice in it.product(*(tuple(h for h in range(3)if h!=U['h'])for U in R)):
          B=[]
          for h in range(3):
             L=[p['paired'][h].T for p,c in zip(R,choice)if c==h]
             M=sp.Matrix.vstack(*L)if L else sp.zeros(0,dd[h])
             B.append(M)
          key=tuple(tuple(map(tuple,M.rref()[0].tolist()))for M in B)
          if (r,key)in seen:continue
          seen.add((r,key))
          Y0=Y.copy()
          for h,M in enumerate(B):
             A=sp.Matrix.hstack(*M.nullspace()).T
             Y0=apply(Y0,h,A)
          Y1,d=compact(Y0);lb=max(d);proof=('flat',None)
          if lb==k-1:
             for h in range(3):
                if d[h]<2:continue
                q,m=koszul(Y1,d,h,1)
                if q>lb:lb=q;proof=('wedge',[h,m])
             if lb<k:
                q,w=commutator(Y1,d,k)
                if q>lb:lb=q;proof=('commutator',w)
          C[(r,lb)]+=1
          if lb>=k:
             res=dict(pins=J,choice=choice,shape=d,lb=lb,proof=proof)
             break
       if res:break
    print(X['exterior'],'winner',res,'tests',len(seen),'summary',dict(C),flush=True)
    O.append(dict(I=X['exterior'],full_I=I,original_shape=dd,pins=V0,certificate=res,tests=len(seen)))
    if time.monotonic()>limit:break
 with Path('FMM-A1847-exceptional-near-pin-quotient-result.json').open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
