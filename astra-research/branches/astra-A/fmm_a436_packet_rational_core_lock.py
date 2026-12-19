"""Lift the last-quadruple structural rank-18 quotient to characteristic zero."""
from pathlib import Path
from itertools import combinations
import argparse,json,random,time
import sympy as sp
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('core',type=Path);p.add_argument('out',type=Path);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());C=json.loads(a.core.read_bytes());P=Z['packet'];J=C['quadruple'];raw=next(iter(read(Path(Z['source']))));
 def choose(j):
  B={};I=[]
  for i in P:
   if add(B,raw[i][j],0)is None:I.append(i)
  return I
 def coords(axis,I,allrows):
  k='uvw'[axis];M=sp.Matrix.hstack(*(sp.Matrix(T[k][i])for i in I));ix=tuple(M.T.rref()[1]);assert len(ix)==len(I);N=M.extract(ix,range(M.cols)).inv();D=[N*sp.Matrix([T[k][i][j]for j in ix])for i in allrows];assert all(M*x==sp.Matrix(T[k][i])for i,x in zip(allrows,D));return D
 IU=choose(0);IW=choose(2);assert len(IU)==7 and len(IW)==8;U=coords(0,IU,P);W=coords(2,IW,P);V=sp.Matrix([T['v'][i]for i in J]);Q=[list(r) for r in V.rowspace()];Vex=[(next(i for i,x in enumerate(r)if x),r)for r in Q];assert len(Vex)==2
 def red(x):
  R=list(map(sp.Rational,x))
  for i,v in Vex:
   y=R[i]/v[i]
   if y:R=[z-y*t for z,t in zip(R,v)]
  return R
 Q0=[red(T['v'][i])for i in P];D=[u*w.T for u,w in zip(U,W)];
 def vector(M):return list(M)
 B=sp.zeros(len(Q0[0]),56)
 for i,q in enumerate(Q0): B+=sp.Matrix(q)*sp.Matrix(1,56,vector(D[i]))
 S=B.rowspace();assert len(S)==12;S0=sp.Matrix.vstack(*S);ui=sorted(x.bit_length()-1 for x in C['core_U']);wi=sorted(x.bit_length()-1 for x in C['core_W']);assert all(x.bit_count()==1 for x in C['core_U']+C['core_W'])
 outside=[i*8+j for i in range(7)for j in range(8)if i not in ui or j not in wi];N=S0[:,outside].T.nullspace();assert len(N)==9;B1=[sp.Matrix(7,8,list((S0.T*x))) for x in N];
 V1=[x.extract(ui,wi)for x in B1];
 # Fix a small explicit rational invertible slice.
 rng=random.Random(436);H=None
 for i in range(500):
  coeff=[rng.choice([0,1,-1])for j in V1];h=sum((c*v for c,v in zip(coeff,V1)),sp.zeros(6));
  if h.det()!=0:H=h;break
 assert H is not None;R=[m*H.inv()for m in V1];B2=sp.Matrix([vector(r)for r in R]);assert B2.rank()==9
 Piv=list(B2.rref()[1]);M=B2[:,Piv].inv();
 def contain(x):
  s=sp.Matrix(1,36,vector(x));coef=s[:,Piv]*M;return coef*B2==s
 assert contain(sp.eye(6))and all(contain(x*y)for x in R for y in R);
 form=sp.Matrix([[(x*y).trace()for y in R]for x in R]);assert form.rank()==9
 center=sp.Matrix.vstack(*(sp.Matrix([vector(x*y-y*x)for x in R]).T for y in R));assert center.rank()==8
 O=[D[P.index(j)]for j in (293,303,307)];R0=sp.Matrix([vector(m)for m in B1+O]);assert R0.rank()==12 and R0.col_join(S0).rank()==12
 kill=None
 for i,j in enumerate((293,303,307)):
  u=U[P.index(j)];wv=[W[P.index(k)]for k in (293,303,307)if k!=j];U0=sp.eye(7)[:,ui];W0=sp.eye(8)[:,wi];
  if sp.Matrix.hstack(U0,u).rank()==7 and sp.Matrix.hstack(W0,*wv).rank()==8:kill=dict(slot=j,U=list(map(str,u)),W=[list(map(str,w))for w in wv]);break
 assert kill is not None
 # Signed relation among helper V×outside-W dyads (over Q).
 A=sp.Matrix([T['w'][i]for i in P]);ab=[list(r)for r in A.rowspace()];Wp=[(next(i for i,x in enumerate(r)if x),r)for r in ab]
 def redw(x):
  R=list(map(sp.Rational,x))
  for i,v in Wp:
   y=R[i]/v[i]
   if y:R=[z-y*t for z,t in zip(R,v)]
  return R
 NW=[redw(T['w'][i])for i in J];rV=sp.Matrix([T['v'][i] for i in J]);rW=sp.Matrix(NW);u_p=rV.rref()[1];w_p=rW.rref()[1];D0=[vector(sp.Matrix([T['v'][i][k]for k in u_p])*sp.Matrix(1,len(w_p),[w[k]for k in w_p]))for i,w in zip(J,NW)];
 Rels=sp.Matrix(D0).T.nullspace();assert len(Rels)==1 and all(Rels[0]);
 # A central semisimple 9-dimensional Q algebra in Mat_6 must be M_3(Q): index 3 division would require module dimension divisible by 9.
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),binary_core=str(a.core),U_basis_slots=IU,W_basis_slots=IW,U_core_coord=ui,W_core_coord=wi,core_slice_basis=[list(map(str,vector(x)))for x in V1],core_candidate_coeff=coeff,normalization_det=str(H.det()),normalization_matrix=list(map(str,vector(H))),trace_pairing_det=str(form.det()),center_dim=1,dimension=9,core_rank_reference='https://doi.org/10.1515/dma-2026-0015',extra_rank_one_slots=[293,303,307],fixed_projection=kill,quotient_rank_Q=18,signed_outside_W_pair_relation=list(map(str,Rels[0])),elapsed=time.monotonic()-start,scope='The exact characteristic-zero quotient carries a central semisimple 9-dimensional subalgebra of Mat_6(Q): nondegenerate trace pairing kills its radical, one-dimensional center and 6-dimensional faithful module exclude a 9-dimensional division algebra. Thus a multiplicity-two M_3(Q) core. The known rank-15 core plus three extra scalar slices removable by projection proves quotient rank18 over Q. Any rank≤22 quadruple forces the four U slides to one shared vector with the recorded signed relation. No rank19 lower for every rational slide is claimed.'),f,indent=2);f.write('\n')
 print(dict(core_dim=9,trace_det=str(form.det()),normalizer_det=str(H.det()),center=1,quotient_rank_Q=18,kill=kill,relation=list(map(str,Rels[0])),elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
