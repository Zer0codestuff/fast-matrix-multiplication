#!/usr/bin/env python3
from pathlib import Path
src=Path('verify_D934_DPS48_six_palette_residual_support.py').read_text()
i=src.index(' A0=[];B0=[];Den=[]')
exec(src[:i].replace('def main():','def prepare():')+' return C,G,I0,I1,P\n')
from verify_D948_DPS48_explicit_palette_torus import model
from scout_D950_DPS48_exterior_pair_invariants import rf,rstr

def build():
 Q=prepare();P=model();out=[]
 for a in range(3):
  C=Q[0][a]
  cyc,rev,sign,ea,da,_=P[a]
  S,F=zip(*[(v,u)if rev else (u,v)for u,v in C])
  V={r[1]:F[j] for j,r in enumerate(da)if r[0]=='frame'}
  U={k:S[j] for j,k in enumerate(ea)}
  B={}
  for k in range(4):
   i,j=cyc[k],cyc[(k+1)%4]
   # Canonical plus/minus positions are already signed in ea; diagonal signs cancel.
   P0,Q0=U[k,0],U[k,1]
   X=rf(sum(Q0*V[j])*sum(P0*V[i]),sum(Q0*V[i])*sum(P0*V[j]))
   B[k]=X
  assert B[0]==B[2] and B[1]==B[3]
  for k in range(2):
   A,B0=B[k]
   print(a,k,rstr((A,B0)),'numer-minus-den',str(A-B0),flush=True)
  out.append([B[0],B[1]])
 return out
if __name__=='__main__':build()
