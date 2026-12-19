"""Reconstruct strict binary rank15 scheme from six bridge factors and separately seek integer signs."""
from pathlib import Path
from itertools import product
import argparse,json,collections,z3
from fmm_a500_exact_macro_grade_dictionary_cover import bx,coordinates
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix
from fmm_a502_verify_and_lift_escape8_ternary import kron

def word(u,w):return sum(u<<(6*j)for j in ix(w))
def main():
 P=argparse.ArgumentParser();P.add_argument('source',type=Path);P.add_argument('out',type=Path);P.add_argument('--seconds',type=int,default=5);a=P.parse_args()
 d=json.loads(a.source.read_text());BB=d['witness'];assert BB
 atoms=[1,32,3855,17408,43690,49152,60942];L=[(1,1),(2,2)]
 for z in atoms:
  G=[(z>>(4*p))&15 for p in range(4)];U=next(x for x in G if x);assert all(x in [0,U]for x in G);W=sum(1<<p for p,x in enumerate(G)if x);L.append((U<<2,W<<2))
 L.extend((u,w)for u,v,w in BB);B,K=bx([word(*t)for t in L]);assert len(B)==15 and not K
 V=[]
 for i,j in product(range(3),repeat=2):
  x=coordinates(word(1<<(2*i),1<<(2*j))^word(2<<(2*i),2<<(2*j)),B);assert x is not None;V.append(x)
 S=[(u,sum(((x>>i)&1)<<j for j,x in enumerate(V)),w)for i,(u,w)in enumerate(L)];E={(2*i+s,3*i+j,2*j+s)for i,j,s in product(range(3),range(3),range(2))};assert kron(S)==E
 E4=sum(1<<i for i in [1,2,3,6]);assert all(not(v&~E4)for u,v,w in S[9:]);assert all(v&~E4 for u,v,w in S[:9])
 status='skipped';lift=None
 if a.seconds:
  solver=z3.Solver();solver.set(timeout=1000*a.seconds);A=[[[z3.Bool(f'a{t}_{k}_{j}')if j in ix(x)else None for j in range((6,9,6)[k])]for k,x in enumerate(z)]for t,z in enumerate(S)]
  for t,z in enumerate(S):
   for k in (0,2):solver.add(z3.Not(A[t][k][next(ix(z[k]))]))
  for i,j,k in product(range(6),range(9),range(6)):
   Z=[z3.Xor(z3.Xor(b[0][i],b[1][j]),b[2][k])for b in A if b[0][i]is not None and b[1][j]is not None and b[2][k]is not None];goal=int((i,j,k)in E);assert (len(Z)-goal)%2==0 and len(Z)>=goal
   if Z:solver.add(z3.PbEq([(z,1)for z in Z],(len(Z)-goal)//2))
  status=str(solver.check())
  if status=='sat':
   m=solver.model();B=[tuple(tuple(0 if x is None else (-1 if z3.is_true(m.eval(x,model_completion=True))else 1)for x in A[t][k])for k in range(3))for t in range(15)];assert all(sum(u[i]*v[j]*w[k]for u,v,w in B)==int((i,j,k)in E)for i,j,k in product(range(6),range(9),range(6)))
   lift=a.out.with_name(a.out.stem+'-TERNARY-EXACT.json');U=[list(u)for u,v,w in B];V=[list(w[j*2+s]for s,j in product(range(2),range(3)))for u,v,w in B];W=[list(v[i*3+j]for j,i in product(range(3),range(3)))for u,v,w in B]
   with lift.open('x')as f:json.dump(dict(n=[3,2,3],m=15,u=U,v=V,w=W),f,separators=(',',':'));f.write('\n')
 data=dict(E4=[2,4,8,64],binary=S,frozen_dot_slots=[0,1],binary_same_dot_output=S[0][1]==S[1][1],binary_outputs=[v for u,v,w in S],verified_coefficients=324,signed_lift=status,signed_artifact=str(lift)if lift else None,source=str(a.source))
 with a.out.open('x')as fp:json.dump(data,fp,indent=2);fp.write('\n')
 print(data,flush=True)
if __name__=='__main__':main()
