"""Exact physical rank and slice-kill check for all isolated twelve hosts."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1957_isolated_nine_C_factor_locus import packets
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
from fmm_a1964_two_host_additivity_matched_projection import projections

def coeffs(F):
 T={}
 for x,y,z in F:
  for (i,u),(j,v),(k,w) in it.product(x.items(),y.items(),z.items()):
   t=i,j,k;T[t]=T.get(t,Q(0))+Q(str(u))*Q(str(v))*Q(str(w))
 return {t:v for t,v in T.items()if v}
def flat(T,h):
 D={}
 for k,v in T.items():D.setdefault((k[(h+1)%3],k[(h+2)%3]),[Q(0)]*36)[k[h]]=v
 return M(list(D.values()))
def readback(P):
 A=sp.Matrix(P.nrows(),P.ncols(),lambda i,j:sp.Rational(str(P[i,j])))
 J=list(A.rref()[1]);I=list(A[:,J].T.rref()[1])
 D=A.extract(I,J).det();assert D
 return len(J),str(D)
def main():
 P=list(packets());result=[]
 for l,(X,S,G,W,B,U)in enumerate(P):
  F=[[S[i][h]for h in G]for i in [*sum(W,[]),*X['I']]]
  T=coeffs(F);K=marginal_pivots(tensor(F))[2];assert len(K)==5
  pre=flat(T,0).rank();assert pre==9
  wins=[]
  B0=[(1,1,0,0,0 if l<3 else -1),(0,0,1,1,0)]
  for dual in it.chain((B0,),projections(5)):
   if len(dual)!=2:continue
   Y={}
   D={k:tuple(Q(str(q))for q in row)for k,row in zip(K,zip(*dual))}
   for (i,j,k),q in T.items():
    if k not in D:continue
    for m,c in enumerate(D[k]):
     key=(i,j,m);Y[key]=Y.get(key,Q(0))+q*c
   Y={k:q for k,q in Y.items()if q}
   A=flat(Y,0);B=flat(Y,1)
   if A.rank()!=4 or B.rank()!=7:continue
   ra,da=readback(A);rb,db=readback(B)
   wins.append(dict(physical_host=sum(W,[]),mode_order=G,cut=G[2],coefficient_idx=K,
                    read_forms=[list(map(str,g))for g in dual],killed_A=5,pre_A=pre,
                    post_A=[ra,da],post_B=[rb,db],total_nonzero=len(T),projected_nonzero=len(Y)))
   break
  assert wins,X['I']
  print(X['I'],wins[0],flush=True);result.append(dict(I=X['I'],**wins[0]))
 # The separate 12+12+10 supports have been physically dejoined in A1956.
 B=json.load(open('FMM-A1955-four-anchor-quotient-pressure-result.json'))
 H={tuple(x['I']):x for x in result};closed=[]
 for case in B['data']:
  if case.get('case')!='separated':continue
  C=case['components'];J=case['I']
  assert sorted(map(len,C))==[10,12,12]
  I0=[tuple(i for i in J if i in u)for u in C if len(u)==12]
  assert all(q in H for q in I0)
  assert all(set(H[q]['physical_host'])|set(q) in list(map(set,C))for q in I0)
  LF=[[set(u)for u in C if len(u)==n]for n in (10,12)]
  for h in range(3):
   R=[M([[Q(str(S[i][h].get(j,0)))for j in range(36)]for i in u]).rank()for u in C]
   assert sum(R)==M([[Q(str(S[i][h].get(j,0)))for j in range(36)]for u in C for i in u]).rank()
  closed.append(dict(I=J,blocks=I0,closed_rank=34))
 print('joint separated closures',len(closed),flush=True)
 with Path('FMM-A1965-two-host-projection-physical-replay-result.json').open('x')as file:
  json.dump(dict(hosts=result,closed=closed),file,indent=2)
if __name__=='__main__':main()
