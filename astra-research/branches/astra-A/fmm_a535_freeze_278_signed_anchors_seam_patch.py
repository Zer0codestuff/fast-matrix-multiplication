"""Exact local signed seam replacement, freezing all 278 common rank313 anchors over Z."""
from pathlib import Path
from itertools import product
import argparse,json,collections,hashlib,time
import z3
from fmm_a507_integer_macro_linear_lift_independent import expand

def bit(T):return tuple(sum(1<<j for j,x in enumerate(z)if x&1)for z in T)

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('base',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=75);a=p.parse_args();d=json.loads(a.source.read_bytes());b=json.loads(a.base.read_bytes());Z=list(zip(*(d[k]for k in 'uvw')));X=list(zip(*(b[k]for k in 'uvw')));IX={bit(x):i for i,x in enumerate(X)};IZ={bit(x):i for i,x in enumerate(Z)};C=set(IX)&set(IZ);assert len(C)==278;P=sorted(set(IX)-C);Q=sorted(set(IZ)-C);assert len(P)==len(Q)==35;T=expand([X[IX[p]]for p in P]);s=z3.Solver();s.set(timeout=1000*a.seconds);B=[];A=collections.defaultdict(list);nv=0;dims=[49,63,63];
 def xor(xs):return xs[0]if len(xs)==1 else z3.Xor(xs[0],xor(xs[1:]))
 for i,q in enumerate(Q):
  S=[]
  for k,y in enumerate(Z[IZ[q]]):
   H=[]
   for j,w in enumerate(y):
    if int(w)%2:
     x=z3.Bool(f'z{i}.{k}.{j}')if H or k==1 else z3.BoolVal(False);H.append((j,x));nv+=1
   S.append(H)
  for (i,u),(j,v),(k,w) in product(*S):A[i,j,k].append(xor([u,v,w]));
  B.append(S)
 obstruction=[]
 for i in A.keys()|T.keys():
  z=A.get(i,[]);v=T.get(i,0);h=len(z)-v;assert not h%2
  if not 0<=h<=2*len(z):obstruction.append([list(i),v,len(z)])
 if obstruction:
  print('frozen coefficient magnitude impossible:',len(obstruction),'examples',obstruction[:4],flush=True)
  with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=str(a.base),frozen=len(C),changed=35,status='unsat-coefficient-amplitude',mandatory_sign_escape=obstruction,scope='Even allowing all signs in the changed packet, these integer coefficient magnitudes exceed the total available products with that monomial. Complete obstruction for fixing all common signed anchors, not for fewer anchors.'),fp,indent=2);fp.write('\n')
  return
 for i in A.keys()|T.keys():
  z=A.get(i,[]);v=T.get(i,0);h=len(z)-v;assert not h%2 and 0<=h<=2*len(z)
  if z:s.add(z3.PbEq([(q,1)for q in z],h//2))
 r=s.check();M=None;sha=None;fn=None
 if r==z3.sat:
  m=s.model();R=[]
  for S in B:
   D=[[0]*len0 for len0 in dims];
   for k,H in enumerate(S):
    for i,x in H:D[k][i]=-1 if z3.is_true(m.eval(x,model_completion=True))else 1
   R.append(D)
  assert expand(R)==T
  F=R+[X[IX[t]]for t in sorted(C)];assert expand(F)==expand(X);fn=a.out.with_name(a.out.stem+'-RANK313-TERNARY-EXACT.json');
  with fn.open('x')as fp:json.dump(dict(n=b['n'],m=313,**{v:[x[i]for x in F]for i,v in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n');
  sha=hashlib.sha256(fn.read_bytes()).hexdigest()
 print(str(r),'variables',nv,'common',len(C),'full',str(fn),sha,flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=str(a.base),frozen=len(C),changed=35,variables=nv,status=str(r),path=str(fn)if fn else None,sha256=sha,scope='Each A255 anchor term whose literal factor support survives is held exactly, including all signs. Only the 35 replacement products can change signs. All sparse integer coefficients of the local replacement and original full tensor checked separately.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
