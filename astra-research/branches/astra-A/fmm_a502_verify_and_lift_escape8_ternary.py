"""Independent exact product audit and complete strict ±1 sign-lift for the new rank15 local escape."""
from pathlib import Path
from itertools import product
import argparse,json,collections
import z3

def ix(x):return [i for i in range(x.bit_length())if x>>i&1]
def kron(T):
 C=collections.Counter();
 for u,v,w in T:
  for x in product(ix(u),ix(v),ix(w)):C[x]^=1
 return {x for x,v in C.items()if v}

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('native',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=30);a=p.parse_args();d=json.loads(a.source.read_bytes());T=[tuple(t)for t in d['witness']['scheme']];Y=[tuple(t)for t in json.loads(a.native.read_bytes())['cores'][3]['canonical_slots']];E={(2*i+s,3*i+j,2*j+s)for i,j,s in product(range(3),range(3),range(2))};assert kron(T)==kron(Y)==E
 def matrix(u,w):return sum(u<<(6*i)for i in ix(w))
 V={0};
 for u,v,w in Y:V|={x^matrix(u,w)for x in V}
 assert len(V)==32768 and sum(matrix(u,w)not in V for u,v,w in T)==8;
 s=z3.Solver();s.set(timeout=1000*a.seconds);A=[[[z3.Bool(f'a{t}_{mode}_{j}')if j in ix(x) else None for j in range((6,9,6)[mode])]for mode,x in enumerate(z)]for t,z in enumerate(T)];
 for t,z in enumerate(T):
  for mode in (0,2):s.add(z3.Not(A[t][mode][ix(z[mode])[0]]))
 def xxx(x,y,z):return z3.Xor(z3.Xor(x,y),z)
 for i,j,k in product(range(6),range(9),range(6)):
  Z=[xxx(c[0][i],c[1][j],c[2][k])for c in A if c[0][i]is not None and c[1][j]is not None and c[2][k]is not None];goal=int((i,j,k)in E);assert (len(Z)-goal)%2==0 and len(Z)>=goal;
  if Z:s.add(z3.PbEq([(z,1)for z in Z],(len(Z)-goal)//2))
 r=s.check();sol=None
 if r==z3.sat:
  m=s.model();B=[tuple(tuple(0 if x is None else (-1 if z3.is_true(m.eval(x,model_completion=True))else 1)for x in A[t][mode])for mode in range(3))for t in range(15)];
  for i,j,k in product(range(6),range(9),range(6)):assert sum(u[i]*v[j]*w[k]for u,v,w in B)==int((i,j,k)in E)
  sol=a.out.with_name(a.out.stem+'-TERNARY-EXACT.json');U=[list(u)for u,v,w in B];V=[list(w[j*2+s]for s,j in product(range(2),range(3)))for u,v,w in B];W=[list(v[i*3+j]for j,i in product(range(3),range(3)))for u,v,w in B]
  with sol.open('x')as f:json.dump(dict(n=[3,2,3],m=15,u=U,v=V,w=W),f,separators=(',',':'));f.write('\n')
 print(str(r),'binary exactly eight outside',str(sol),flush=True);
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),native=str(a.native),native_span_size=32768,outside_replay=8,binary_nonzero_target_coefficients=18,binary_checked=324,signed_lift=str(r),solution=str(sol)if sol else None,scope='Independent dictionary membership by all binary subset sums and independent target tensor evaluation via MM index triples, not the A501 linear system. Sign constraints complete for precisely this binary support; ternary lift failure would not exclude other supports or integer coefficients.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
