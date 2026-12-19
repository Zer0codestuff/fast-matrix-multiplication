"""Lift only the 15 changed factors per block, freezing every original other term over Z."""
from pathlib import Path
from itertools import product
import argparse,json,collections,hashlib
import z3

def sp(z):return tuple(tuple((i,x)for i,x in enumerate(l)if x)for l in z)
def expand(S):
 C=collections.Counter();
 for Z in S:
  for ((i,x),(j,y),(k,z))in product(*sp(Z)):C[i,j,k]+=x*y*z
 return {key:v for key,v in C.items()if v}

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('candidates',type=Path);p.add_argument('out',type=Path);a=p.parse_args();d=json.loads(a.source.read_bytes());b=json.loads(a.candidates.read_bytes());c=json.loads(Path(b['core']).read_bytes());O=[list(t)for t in zip(*(d[x]for x in 'uvw'))];L=[];P=[]
 for i,f in enumerate(c['cores']):
  I=f['slots'];R=[O[j]for j in I];T=expand(R);G=next(t['path']for t in b['outputs']if t['mask']==1<<i);g=json.loads(Path(G).read_bytes());A=[list(t)for t in zip(*(g[x]for x in 'uvw'))];A=[A[j]for j in I];
  s=z3.Solver();s.set(timeout=15000);Y=[];N=collections.defaultdict(list);n=0
  for t,Z in enumerate(A):
   J=[]
   for e,L0 in enumerate(sp(Z)):
    w=[]
    for k,(j,v) in enumerate(L0):
     bit=z3.Bool(f'a{i}_{t}_{e}_{j}')if k or e==1 else z3.BoolVal(False)
     w.append((j,bit));n+=1
    J.append(w)
   Y.append(J)
   for (j,u),(k,v),(l,w) in product(*J):N[j,k,l].append(z3.Xor(z3.Xor(u,v),w))
  for key in N.keys()|T.keys():
   t=T.get(key,0);B=N.get(key,[]);h=len(B)-t;assert not h%2 and 0<=h<=2*len(B)
   if B:s.add(z3.PbEq([(z,1)for z in B],h//2))
  r=s.check();M=None;sha=None;rest=None
  if r==z3.sat:
   m=s.model();out=[];
   for t,(Z,J)in enumerate(zip(A,Y)):
    Z0=[[0]*len(x)for x in Z]
    for dim,H in enumerate(J):
     for k,x in H:Z0[dim][k]=-1 if z3.is_true(m.eval(x,model_completion=True))else 1
    out.append(Z0)
   assert expand(out)==T;P.append((I,out));
   path=a.out.with_name(a.out.stem+f'-block{i}-PATCH.json');
   with path.open('x')as fp:json.dump(dict(source=str(a.source),indices=I,terms=out,shape=d['n']),fp,separators=(',',':'));fp.write('\n');
   rest=str(path);sha=hashlib.sha256(path.read_bytes()).hexdigest()
  L.append(dict(block=i,sign_variables=n,status=str(r),integer_coefficients=len(T),patch=rest,sha256=sha));print(L[-1],flush=True)
 F=None
 if len(P)==4:
  X=O.copy();ids=set()
  for I,patch in P:
   for j,z in zip(I,patch):assert j not in ids;X[j]=z;ids.add(j)
  assert all(O[j]==X[j]for j in range(len(X))if j not in ids);assert expand(X)==expand(O)
  F=a.out.with_name(a.out.stem+'-ALL4-TERNARY-EXACT.json');
  with F.open('x')as fp:json.dump(dict(n=d['n'],m=d['m'],**{v:[x[i]for x in X]for i,v in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n')
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),candidate=str(a.candidates),blocks=L,full_frozen=str(F)if F else None,full_sha256=hashlib.sha256(F.read_bytes()).hexdigest()if F else None,scope='Solve each 15-term signed subpacket against its own original integer coefficient tensor, freezing all other signed terms. A positive in all four disjoint blocks proves 16 arithmetic combinations, including original, with no global recertification assumptions.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
