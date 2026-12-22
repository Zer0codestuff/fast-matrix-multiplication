"""Exact width21 fixed-tensor tangents, modulo flips and ambient linear stabilizers."""
from pathlib import Path
import itertools as it,json
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import residue,pivots
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
from fmm_a1371_realize_connected_contact_cascade import flip

def stabilize(T,d):
 N=list((h,i,j)for h in range(3)for i,j in it.product(range(d[h]),repeat=2))
 A=[{(*t[:h],i,*t[h+1:]):v for t,v in T.items()if t[h]==j}for h,i,j in N]
 return N,dependencies(A)[1]
def tangents(S):
 P=marginal_pivots(tensor(S));d=tuple(map(len,P));assert d==(13,13,13)
 T=[[{i:F[h][t]for i,t in enumerate(P[h])if t in F[h]}for h in range(3)]for F in S]
 J=[];names=[]
 for i,F in enumerate(T):
  for h in range(3):
   a,b=(h+1)%3,(h+2)%3
   for j in range(13):
    if h<2 and j==min(F[h]):continue
    q={tuple({h:j,a:u,b:v}[g]for g in range(3)):F[a][u]*F[b][v]for u,v in it.product(F[a],F[b])}
    names.append((i,h,j));J.append(q)
 FF=[]
 for p in (101,65537,m.P):
  A,K=dependencies(J,p);FF.append(dict(p=p,rank=len(A),columns=len(J),nullity=len(K)))
 A,K=dependencies(J)
 def gauge(Y):
  for i,R in enumerate(Y):
   for h in (0,1):
    k=min(T[i][h]);c=R[h].get(k,0)/T[i][h][k]
    if c:m.add(R[h],T[i][h],-c);m.add(R[2],T[i][2],c)
  return {k:Y[i][h][j]for k,(i,h,j)in enumerate(names)if Y[i][h].get(j,0)}
 def zero():return [[{}for _ in range(3)]for _ in T]
 flips=[]
 for h in range(3):
  for i,j in it.permutations(range(len(T)),2):
   if m.ray(T[i][h])!=m.ray(T[j][h]):continue
   X0,Y0=flip(T[i],T[j],h,Q(0));X1,Y1=flip(T[i],T[j],h,Q(1));D=zero()
   for k,U,V in [(i,X0,X1),(j,Y0,Y1)]:
    weights=[T[k][g][min(U[g])]/U[g][min(U[g])]for g in range(3)]
    assert weights[0]*weights[1]*weights[2]==1
    for g in range(3):
     W=V[g].copy();m.add(W,U[g],-1);D[k][g]={a:c*weights[g]for a,c in W.items()}
   flips.append(gauge(D))
 X=stabilize(tensor(T),d);sym=[]
 for a0 in X[1]:
  D=zero()
  for k,c in a0.items():
   h,i,j=X[0][k]
   for w,U in enumerate(T):
    if q:=U[h].get(j,0):m.add(D[w][h],{i:q*c},1)
  sym.append(gauge(D))
 def evalp(W):
  R={}
  for i,c in W.items():m.add(R,J[i],c)
  assert not R
 for U in flips+sym:evalp(U)
 Pf=pivots(flips);Ps=pivots([*Pf.values(),*sym]);Q1=list(pivots(residue(W,Ps)for W in K).values())
 for U in Q1:evalp(U)
 print('jac exact',len(A),len(K),'flip',len(Pf),'stabilizer',len(X[1]),'combined',len(Ps),'nonstructural',len(Q1),flush=True)
 for W in Q1:print('tangent support',sorted({names[i][0]for i in W}),'vars',len(W),flush=True)
 return dict(exact=dict(rank=len(A),nullity=len(K),columns=len(J),flip_dim=len(Pf),stabilizer_dim=len(X[1]),combined=len(Ps),nonstructural=len(Q1)),mod=FF,variables=names,
      basis_P=P,kernel=[[[i,str(v)]for i,v in W.items()]for W in Q1])
def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json')
 D=json.loads(Path('FMM-A1435-disjoint-marginal-losses-final-core-result.json').read_text());A=m.evaluation(m.A['base'])
 out=[]
 for label,T in [('new',S[-21:]),('stock',[A[j]for j in D['large']])]:
  print(label,flush=True);out.append(dict(seed=label,**tangents(T)))
 with Path('FMM-A1465-width21-nonnative-tangent-atlas-result.json').open('x')as file:json.dump(out,file,indent=2)
if __name__=='__main__':main()
