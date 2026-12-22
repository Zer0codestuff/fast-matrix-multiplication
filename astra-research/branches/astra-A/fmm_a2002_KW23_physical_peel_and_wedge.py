"""Exact arbitrary-decomposition lower for the aligned KW/A1538 packet."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1956_four_anchor_independent_replay import rows,null,dot
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
def physical(F):
 return [[[Q(str(v.get(i,0)))for i in range(36)]for v in t]for t in F]
def wedge(T,d,h):
 a,b=(h+1)%3,(h+2)%3;n=d[h]
 I=list(it.combinations(range(n),2));J=list(it.combinations(range(n),3));J0={x:i for i,x in enumerate(J)}
 W=M(len(J)*d[b],len(I)*d[a])
 for q,c in T.items():
  g=q[h]
  for i,t in enumerate(I):
   if g in t:continue
   j=J0[tuple(sorted((*t,g)))]*d[b]+q[b]
   W[j,i*d[a]+q[a]]+=Q(str(c))*(-1)**sum(x<g for x in t)
 return W
def main():
 P='FMM-A2000-KW-A1538-aligned-localized-core-result.json';Z=json.load(open(P));R=[]
 for which in ('core_original','core_new'):
  F=[[decode(w)for w in f]for f in Z[which]];S=physical(F)
  J=list(range(len(F)));C=[]
  while True:
   choice=None
   for i in J:
    M0=[M([S[j][h]for j in J if j!=i])for h in range(3)]
    H=[h for h in range(3)if M(M0[h].tolist()+[S[i][h]]).rank()>M0[h].rank()]
    if len(H)>=2:choice=(i,H[:2],M0);break
   if choice is None:break
   i,H,M0=choice;eq=[]
   for h in H:
    q=next(c for c in null(M0[h].tolist(),36) if dot(c,S[i][h]))
    z=dot(q,S[i][h]);v=[a/z for a in q]
    assert all(not dot(v,S[j][h])for j in J if j!=i)and dot(v,S[i][h])==1
    eq.append([h,[[j,str(a)]for j,a in enumerate(v)if a]])
   C.append(dict(remove=i,pins=eq));J.remove(i)
  U,d=compact(tensor([F[i]for i in J]))
  h=d.index(5);W=wedge(U,d,h)
  E,K=W.rref();H0=[next(j for j in range(W.ncols())if E[i,j])for i in range(K)]
  V=M([[W[i,j]for j in H0]for i in range(W.nrows())]);E1,K1=V.transpose().rref();assert K1==K
  H1=[next(j for j in range(W.nrows())if E1[i,j])for i in range(K)]
  D=M([[W[i,j]for j in H0]for i in H1]).det();assert D
  assert (K+5)//6==len(J)
  item=dict(tape=which,charges=C,remain=J,shape=d,wedge_axis=h,wedge_rank=K,capacity=6,minor=str(D),selected_rows=H1,selected_columns=H0,rank=len(C)+len(J))
  print({k:v if k!='charges'else len(v)for k,v in item.items()if k not in ('selected_rows','selected_columns')},flush=True);R.append(item)
 with Path('FMM-A2002-KW23-exact-rank-proof-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
