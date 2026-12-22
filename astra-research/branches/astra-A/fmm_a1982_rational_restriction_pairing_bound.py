"""Exact finite pairing upper on factor deaths; independent verifier evaluates
a slow primal-product count for each returned maximizing pair."""
from pathlib import Path
import json,itertools as it,subprocess
from fractions import Fraction as Q
from flint import fmpq_mat as M
from fmm_a1978_D1041_8_to_6_coordinate_frontier import load
from fmm_a1981_rational_projection_finite_grassmann_bound import norm,primitive_reduce
def prep(F,h):
 R=[]
 for T in F:
  A=M([T[h][j:j+8]for j in range(0,64,8)])
  L=norm(A.transpose().tolist());K=norm(A.tolist())
  r=len(L);assert r==len(K)
  r0=primitive_reduce(L,2);r1=primitive_reduce(K,2)
  n=[sum((T[h][8*i+j]%2)<<i for i in range(8))for j in range(8)]
  R.append([r,*n,*sorted(r0),*sorted(r1)])
 return R
def replay(F,x,y,a,b):
 L={0,x,y,x^y};K={0,a,b,a^b}
 D=[]
 for v in range(256):
  if not (v&a).bit_count()%2 and not (v&b).bit_count()%2:D.append(v)
 k=0
 for F0 in F:
  r,*Z=F0;N=Z[:8];S=Z[8:]
  u=set(S[:1<<r]);v=set(S[1<<r:])
  du=(len(L&u)).bit_length()-1;dv=(len(K&v)).bit_length()-1
  if du+dv<r:continue
  keep=True
  for x0 in D:
   q=0
   for j in range(8):
    if (x0>>j)&1:q^=N[j]
   if q not in L:keep=False;break
  k+=keep
 return k

def main():
 P=Path('../astra-D')
 D=[('D1041',load())]+[(tag,json.loads(P.joinpath(name).read_text())['term_factors'])for tag,name in
     (('D1046','verify-D1046-DPS48-all-ring-336-Eisenstein.json'),('D1047','verify-D1047-DPS48-all-ring-rank336-small-inner-gauges.json'))]
 R=[]
 for tag,F in D:
  V=[prep(F,h)for h in range(3)]
  text=''.join(str(len(U))+'\n'+''.join(' '.join(map(str,v))+'\n'for v in U)for U in V)
  out=subprocess.run(['./fmm_a1982_rational_restriction_pairing_bound'],input=text,check=True,capture_output=True,text=True)
  W=[]
  for h,line in enumerate(out.stdout.splitlines()):
   n,s,a,b,c,d=map(int,line.split())
   assert replay(V[h],a,b,c,d)==n
   W.append(dict(axis=h,upper=n,SUM=s,KL=[a,b],KR=[c,d]))
  assert len(W)==3
  bound=len(F)-sum(x['upper']for x in W)
  print(tag,W,'survivors bound',bound,flush=True)
  R.append(dict(tag=tag,factor_maxima=W,rational_survivors=bound))
 with Path('FMM-A1982-D1041-rational-pairing-bound-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
