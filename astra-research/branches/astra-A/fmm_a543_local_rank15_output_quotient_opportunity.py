"""Find explicit low-rank deleted-output quotients inside exact local rank15 algorithms."""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
import argparse,json,collections
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal
from fmm_a486_macro_native_bridge_overlap_algebra import dy,quotient
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix
from fmm_a492_verified_mixed_bridge_seed_generator import coeff
from fmm_a494_native_escape_two_outside_dyads import reconstruct

def canon(U):
 J=eliminate(U)
 for i in sorted(J,reverse=True):
  for j in sorted(J):
   if j<i and J[j]>>i&1:J[j]^=J[i]
 return tuple(sorted(J.values()))

def tpose(A):return sum(((A>>(3*i+j))&1)<<(3*j+i)for i,j in product(range(3),repeat=2))

def exc(A):
 for U in (A,tuple(tpose(x)for x in A)):
  for a in range(1,8):
   V=[sum((((x>>(3*j)&a).bit_count()%2)<<j)for j in range(3))for x in U];
   if rank(V)==3:return False
 return True

def orbits(P):
 H={};Hrep=[]
 for l in P.read_text().splitlines():
  if not l.startswith('ORBIT '):continue
  q=tuple(map(int,l.split()[1:4]));n=int(l.split()[4]);Z=canon(q);C=[Z];S={Z};
  for A in C:
   L=[tuple(tpose(t)for t in A)];
   for i,j in product(range(3),repeat=2):
    if i==j:continue
    L.append(tuple(t^(((t>>(3*i))&7)<<(3*j))for t in A));L.append(tuple(t^sum(((t>>(3*r+i))&1)<<(3*r+j)for r in range(3))for t in A));
   for R in L:
    v=canon(R)
    if v not in S:C.append(v);S.add(v)
  assert len(C)==n;idx=len(Hrep);Hrep.append(q)
  for R in C:assert R not in H;H[R]=idx
 assert len(H)==8547
 return H,Hrep

def native(T):
 W=[dy(u,w,6)for u,v,w in T];X=[u for u,v,w in T];Y=[w for u,v,w in T];W0=dy(40,63,6);D=W+[W0];X+=[40];Y+=[63];V=[sum(1<<j for j,z in enumerate(T)if z[1]>>p&1)for p in range(9)];E=[0]*9
 for p in range(9):
  E[p]=0
  for i in ix(V[p]):E[p]^=W[i]
 Q=[]
 for j in range(16):
  I=[i for i in range(16)if i!=j];L=reconstruct([D[i]for i in I],E);Q.append([(X[q],v,Y[q])for q,v in zip(I,L)]);
 return Q

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('orbits',type=Path);p.add_argument('out',type=Path);p.add_argument('--alt',type=Path,action='append',default=[]);a=p.parse_args();d=json.loads(a.source.read_bytes());T=[tuple(z)for z in d['cores'][3]['canonical_slots']];E=coeff(T,6,9,6);R=native(T);D=[f'native-{i}'for i in range(len(R))];
 for f in a.alt:
  if f.suffix=='.log':
   z=f.read_text().splitlines();i=z.index('ALTERNATIVE 15');R.append([tuple(map(int,x.split()))for x in z[i+1:i+16]]);D.append(str(f))
  else:
   z=json.loads(f.read_bytes());
   if 'solutions'in z:
    for i0,x in enumerate(z['solutions']):R.append([tuple(q)for q in x['scheme']]);D.append(str(f)+':'+str(i0))
   elif 'witness'in z:R.append([tuple(q)for q in z['witness']['scheme']]);D.append(str(f))
 H,Rep=orbits(a.orbits);opt=[(0,None,None)for _ in range(7)];V={};repeat=[];W=[];
 for l,T0 in zip(D,R):
  assert coeff(T0,6,9,6)==E and len(T0)==15;C=collections.Counter(w[1]for w in T0)
  if max(C.values())>=2:
   E0=max(C,key=C.get);repeat.append(dict(source=l,line=E0,count=C[E0],scheme=T0));
  for t in {canon(x)for x in combinations(C,3)if rank(x)==3}:
   i=H.get(t)
   if i is None:continue
   K=eliminate(t);n=sum(c for x,c in C.items()if not normal(x,K));
   if n>opt[i][0]:opt[i]=(n,l,t)
   if n>=5:W.append(dict(source=l,orbit=i,plane=t,terms_killed=n,full_scheme=T0));
 print('family',len(R),'line repeats',len(repeat),'best killed each',[(i,x[0])for i,x in enumerate(opt)],'rank10 quotient certificates',len(W),flush=True);
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),family=len(R),repeated_line_witnesses=repeat,exceptional_plane_optima=[dict(orbit=i,representative=Rep[i],kill=n,source=l,actual_plane=t)for i,(n,l,t)in enumerate(opt)],exceptional_rank10_witnesses=W,scope='Each seed independently reexpands the full core. Any repeated output gives an exact rank≤13 one-line quotient; any 5 or more outputs in a 3-space gives rank≤10 for that quotient. All seven exceptional binary GL3×GL3 and transpose classes independently orbit-recreated in Python; finite seed family only.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
