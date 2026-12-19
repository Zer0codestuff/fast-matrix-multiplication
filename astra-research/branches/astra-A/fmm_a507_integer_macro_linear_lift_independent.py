"""Independent integer full-coefficient replay of the exact four-core compact lift."""
from pathlib import Path
from itertools import product
import argparse,json,collections,hashlib
from fractions import Fraction

def sp(z):return tuple(tuple((i,x)for i,x in enumerate(l)if x)for l in z)
def expand(S):
 C=collections.Counter();
 for Z in S:
  for ((i,x),(j,y),(k,z))in product(*sp(Z)):C[i,j,k]+=x*y*z
 return {key:v for key,v in C.items()if v}

def abstensor(D0):
 def col(A,j):return A[j]
 L=[]
 for b,i,j,k in product(range(4),range(3),range(3),range(2)):
  U=col(D0[0],6*b+2*i+k);W=col(D0[2],6*b+2*j+k);V=col(D0[1],9*b+3*i+j)if b<3 else [sum(D0[1][9*q+3*i+j][p]for q in range(3))for p in range(len(D0[1][0]))];L.append((W,V,U))
 return L

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();d=json.loads(a.source.read_bytes());T=json.loads(Path(d['base']).read_bytes());Q=json.loads(Path(d['source']).read_bytes());P=set(i for q in Q['cores']for i in q['slots']);assert len(P)==60
 U=[list(map(Fraction,z))for z in d['global_lift'][0]];V=[list(map(Fraction,z))for z in d['global_lift'][1]];W=[list(map(Fraction,z))for z in d['global_lift'][2]];assert all(x.denominator==1 for A in [U,V,W]for z in A for x in z)
 L=[[[int(x)for x in z]for z in A]for A in [U,V,W]];M=abstensor(L);E=expand(M);F=expand([tuple(T[k][i]for k in 'uvw')for i in sorted(P)]);assert E==F;
 G=expand([tuple(T[k][i]for k in 'uvw')for i in range(T['m'])if i not in P]+M);H=expand([tuple(T[k][i]for k in 'uvw')for i in range(T['m'])]);assert G==H;
 A=[max(abs(x)for z in D for x in z)for D in L];print('macro coefficient count',len(E),'max lift',A,'full support',len(G),flush=True);
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),max_abs_lift=A,macro_nonzero=len(E),full_nonzero=len(G),verified_macro_slots=sorted(P),lift_entries_sha=hashlib.sha256(json.dumps(L,separators=(',',':')).encode()).hexdigest(),scope='Independently expands the 72 naive products of the four coupled integer blocks directly into original scalar coordinates, and verifies all integer residual coefficients of both macro and full 7×7×9 tensor. This replay relies on none of the split-algebra or Kronecker identification equations.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
