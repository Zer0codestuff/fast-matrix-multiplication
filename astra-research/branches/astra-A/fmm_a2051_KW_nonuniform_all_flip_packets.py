"""Exact marginal-intersection closure for the new strict153 tape."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a2005_KW25_small_exact_pin_geometry import cut,rankone
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def audit(Q0,F):
 P=Q0.copy();trace=[]
 while True:
  X=[[pivots(F[i][h]for i in g)for h in range(3)]for g in P]
  B=[]
  for i,j in combinations(range(len(P)),2):
   for h,(a,b)in enumerate(zip(X[i],X[j])):
    if len(a)+len(b)>len(pivots(list(F[k][h]for k in P[i]+P[j]))):
     B.append((i,j,h));break
  if not B:break
  T=list(range(len(P)))
  def rt(i):
   while T[i]!=i:i=T[i]
   return i
  for i,j,h in B:T[rt(j)]=rt(i)
  U={}
  for i,g in enumerate(P):U.setdefault(rt(i),[]).extend(g)
  trace.append(dict(count=len(P),pairs=len(B),sizes=sorted(map(len,U.values()))))
  P=list(U.values())
 return P,trace

def main():
 R=[]
 for p,F in load():
  P,trace=audit([[i]for i in range(len(F))],F)
  D=Counter(map(len,P));O=[]
  print(p,'Q packet sizes',D,'sweeps',len(trace),flush=True)
  for G in P:
   if len(G)<=1:continue
   T,d=compact(tensor([F[i]for i in G]));r=len(G);best=max(d);proof=['slice',best]
   for h,n in enumerate(d):
    if best>=r:break
    for s in (1,2,3,4):
     if s>=n or __import__('math').comb(n,s)*d[(h+1)%3]>2400:continue
     x,z=koszul(T,d,h,s)
     if x>best:best=x;proof=['Koszul',h,s,z]
     if best>=r:break
   if best<r:
    z,e=commutator(T,d,r)
    if z>best:best=z;proof=['commutator',e]
   O.append(dict(G=G,d=d,r=r,lower=best,proof=proof))
  open0=[z for z in O if z['lower']<z['r']]
  print(p,'unclosed',[(z['r'],z['d'],z['lower'])for z in open0],flush=True)
  R.append(dict(p=p,packets=P,closure=trace,proofs=O,open=open0))
 with Path('FMM-A2051-KW-nonuniform-all-flip-packets-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
