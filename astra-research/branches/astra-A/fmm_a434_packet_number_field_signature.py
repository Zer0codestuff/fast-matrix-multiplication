"""Exact characteristic signatures of the packet and its V-quotient; no rank claim from flattenings alone."""
from pathlib import Path
from fractions import Fraction
import argparse,json,time

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--exclude',type=int,nargs='*',default=[]);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());P=[i for i in Z['packet']if i not in a.exclude];R=[];J=[297,300,302,310];
 for char in (0,2,3,5,7,11,17,101):
  norm=(lambda a:a%char) if char else Fraction
  def inv(x):return pow(int(x),-1,char)if char else 1/x
  def reduce(B,x):
   x=list(x)
   for k,v in sorted(B.items()):
    z=x[k]
    if z:x=[norm(a-z*b)for a,b in zip(x,v)]
   return x
  def add(B,x):
   R=reduce(B,x);i=next((i for i,t in enumerate(R)if t),None)
   if i is not None:
    c=inv(R[i]);B[i]=[norm(c*t)for t in R];return True
   return False
  def basis(R):
   W={}
   for x in R:add(W,x)
   return W
  A=[[tuple(norm(y)for y in T[k][i])for i in P]for k in 'uvw'];E=[[tuple(norm(y)for y in T[k][i])for i in J]for k in 'uvw'];F=[basis(V)for V in A];D=[basis(V)for V in E];flags=[len(basis([reduce(F[j],v)for v in V]))for j,V in enumerate(E)];
  A0=[A[0],[tuple(reduce(D[1],v))for v in A[1]],A[2]];M=[basis(V)for V in A0];
  V=[[tuple(v[j]for j in sorted(B))for v in U]for U,B in zip(A0,M)];
  def make_flats(V):
   Q=[]
   for mode in range(3):
    x=(mode+1)%3;y=(mode+2)%3;n0=len(V[mode][0]);k0=len(V[x][0])*len(V[y][0]);R0=[[norm(0)]*k0 for i in range(n0)];
    for X,U,W in zip(V[mode],V[x],V[y]):
     D0=[norm(u*w)for u in U for w in W];
     for j,v in enumerate(X):
      if v:R0[j]=[norm(a+v*b)for a,b in zip(R0[j],D0)];
    Q.append(R0)
   return Q
  flats=make_flats(V);ranks=list(map(lambda X:len(basis(X)),flats));
  V1=[[tuple(v[j]for j in sorted(B))for v in U]for U,B in zip(A,F)];rank_old=list(map(lambda X:len(basis(X)),make_flats(V1)));
  # Record actual slice image intersection with the literal original dyads, avoiding guesswork from modular patterns.
  S=basis(flats[1]);seen=[]
  for idx,v,w in zip(P,V[2],V[0]):
   x=[norm(t*u)for t in v for u in w];
   if any(x)and not any(reduce(S,x)):seen.append(idx)
  rec=dict(characteristic=char,old_factor_dims=list(map(len,F)),old_flattenings=rank_old,helper_dims=list(map(len,D)),helper_dims_outside=flags,V_quot_factor_dims=list(map(len,M)),V_quot_flattenings=ranks,literal_old_dyads_in_V_quotient=seen,projected_pivots=[sorted(B)for B in M]);R.append(rec);print(rec,flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),records=R,excluded=a.exclude,elapsed=time.monotonic()-start,scope='Characteristic zero uses exact Fractions. Other records are exact finite fields. Ranks of the three tensor unfoldings and literal dyad incidence are invariants, not upper/lower rank certificates beyond flattening.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
