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
 P=json.loads(Path('FMM-A1780-six-minimal-interface-targets-result.json').read_text());A0=json.loads(Path('FMM-A1788-independent-six-two-anchor-checks-result.json').read_text())['forms']
 for X,A in zip(P,A0):
    from fractions import Fraction as Q
    from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
    a = {i:Q(q)for i,q in enumerate(A['within_a'])if Q(q)}
    h = A['axis'];F0=pivots([a]);I=[i for i in X['full_I']if i not in X['I']]
    Z=[[residue(U,F0) if g==h else U for g,U in enumerate(S[i])]for i in I]
    Y,dd=compact(tensor([F for F in Z if all(F)]));V0=[U for h in range(3)for U in pin(Y,dd,h)]
    V=[dict(h=p['h'],f=cv(p['f']),paired=[cv(u)if u is not None else None for u in p['paired']])for p in V0]
    print(X['I'],'pins',dict(co.Counter(U['h']for U in V)),flush=True)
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
    print(X['I'],'winner',res,'tests',len(seen),'summary',dict(C),flush=True)
    O.append(dict(I=X['I'],full_I=I,original_shape=dd,pins=V0,certificate=res,tests=len(seen)))
    if time.monotonic()>limit:break
 with Path('FMM-A1792-projected-nine-exact-pin-quotient-result.json').open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
