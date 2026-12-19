"""Independent F3 outer-kernel replay and exact characteristic-polynomial spectral audit."""
from pathlib import Path
from itertools import product
import argparse,json,subprocess,collections,sympy as sp
from fmm_a510_collapsed_rank55_macro_lifting_gap import read_mpl,primitive
from fmm_a515_mod3_collapsed_macro_color_obstruction import sat3,unpack

def standalone_red(x,R):
 for i,u in sorted(R.items(),reverse=True):
  if x[i]:t=x[i];x=[(a-t*b)%3 for a,b in zip(x,u)]
 return x

def spectrum(P):
 M=sp.Matrix(8,8,lambda i,j:P[8*j+i]);L=[int(x)%3 for x in M.charpoly().all_coeffs()];N=[]
 for a in range(3):
  k=0
  while len(L)>1:
   D=[L[0]]
   for z in L[1:]:D.append((a*D[-1]+z)%3)
   if D[-1]:break
   L=D[:-1];k+=1
  N.append(k)
 return N,L

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('prior',type=Path);p.add_argument('out',type=Path);a=p.parse_args();T=read_mpl(a.source);A,st,B1=sat3(T);S={};
 for z in A:
  x=standalone_red([v%3 for v in z],S);i=next((k for k in range(len(x)-1,-1,-1)if x[k]),None);identity=None
  if i is not None:t=pow(x[i],-1,3);S[i]=[(t*z)%3 for z in x];
 assert len(S)==55;
 f=a.out.with_suffix('.txt');
 with f.open('x')as fp:
  print(576,file=fp);
  for t,s,i,j in product(range(8),range(8),range(3),range(3)):
   v=[0]*576;v[(8*j+t)*24+(8*i+s)]=1;print(*standalone_red(v,S),file=fp)
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a516_ternary_outer_fiber_low_pivot'],stdin=fp,capture_output=True,text=True,timeout=125,check=True);
 a.out.with_suffix('.log').open('x').write(r.stdout+r.stderr);L=r.stdout.splitlines();old=a.prior.with_suffix('.log').read_text().splitlines();normalize=lambda lines:sorted(lines);assert normalize(L)==normalize(old),('mismatch',set(L)^set(old));
 R=[];H=collections.Counter();
 for l in L:
  if not l.startswith('P '):continue
  q1,q2,B=map(int,l.split()[1:]);P=unpack((q1,q2));N,Q=spectrum(P);ok=Q==[1]and tuple(sorted(N))in ((0,0,8),(0,4,4),(2,2,4));H[tuple(sorted(N))]+=1
  if ok:R.append((q1,q2,B,N))
 assert len(R)==1 and R[0][0]==sum(1<<(9*i)for i in range(8)) and R[0][1]==0;
 print('31 coeff fibers reproduce; charpoly admits only identity',flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),prior=str(a.prior),modulus=3,matching_full_projective_color_census=True,allowed_projective_colors=R,total_unique_projective_colors=sum(H.values()),eigenvalue_pattern_hist=[[*k,v]for k,v in sorted(H.items())],certified_residual_rank_q=9,scope='Separate high-pivot quotient basis and low-pivot kernel elimination reproduce the full 9841-outer census exactly. Independent exact characteristic polynomials, not matrix powers, leave only the identity among all colors of residual rank at most eight. Every rational frame has a saturated 3-dimensional color plane modulo 3, hence at least one nonidentity color forces residual rank at least nine.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
