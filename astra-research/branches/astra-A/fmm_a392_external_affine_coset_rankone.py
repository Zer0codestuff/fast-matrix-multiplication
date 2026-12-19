"""Saturate selected nonzero affine cosets of the mixed-seed pair-matrix span."""
from pathlib import Path
from collections import defaultdict,Counter
import argparse,json,subprocess,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=40);p.add_argument('--per-case',type=int,default=4);p.add_argument('--take',type=int,default=14);p.add_argument('--start',type=int,default=0);p.add_argument('--transpose',action='store_true');a=p.parse_args();start=time.monotonic();Q=json.loads(a.source.read_bytes());Z=json.loads(Path(Q['source']).read_bytes());u,v=map('uvw'.index,Z['pair']);source=Path(Z['source']);J=json.loads(source.read_bytes());n=J['n'];dim=[n[i]*n[(i+1)%3]for i in range(3)];seed=next(iter(read(source)))
 if a.transpose:u,v=v,u
 original={(t[u],t[v])for t in seed};K=set(original)
 for f in Z['sources']:
  for S in read(Path(f['file'])):K.update((t[u],t[v])for t in S if t[u] and t[v])
 ru,rv=dim[u],dim[v];O=ru+rv;B={};S=0
 def dense(u,v):return sum(v<<(i*rv)for i in pos(u))
 for U,V in sorted(K,reverse=a.transpose):
  x=dense(U,V);add(B,x,0);S|=x
 assert len(B)==Z['rank']
 T={}
 for i in sorted(B,reverse=True):
  x=B[i][0];
  for j in sorted(T):
   if (x>>j)&1:x^=T[j]
  T[i]=x
 P=sorted(T)
 def resid(x):
  for j in P:
   if x>>j&1:x^=T[j]
  return x
 M={j:O+i+1 for i,j in enumerate(pos(S))};A=[];missing=[]
 for i in range(ru):
  for j in range(rv):
   a0,b0=i+1,ru+j+1;z=M.get(i*rv+j,0)
   if z:A.extend(([-z,a0],[-z,b0],[z,-a0,-b0]))
   else:missing.append((i*rv+j,a0,b0))
 A.append(list(range(1,ru+1)));A.append(list(range(ru+1,O+1)));X=defaultdict(list)
 for i,x in T.items():
  for j in pos(x^(1<<i)):X[j].append(M[i]);
 assert len(X)==len(M)-len(T)
 R=[];allD=set();counts=Counter();exe='../astra-F/sat-local/cms/build/cryptominisat5'
 for it,C in enumerate(Q['candidates'][a.start:a.start+a.take],a.start):
  left=min(a.per_case,a.seconds-(time.monotonic()-start));
  if left<1:break
  D={tuple(w['pair'])for w in C['dyads']};
  if 'reference_matrix' in C:
   h=int(C['reference_matrix'],16)
   if a.transpose:h=sum(1<<((j%ru)*rv+j//ru)for j in pos(h))
   ref=resid(h)
  else:
   U,V=C['example_xy'];
   if a.transpose:U,V=V,U
   ref=resid(dense(U,V))
  if a.transpose:D={(b,a)for a,b in D}
  assert ref and all(resid(dense(*d))==ref for d in D)
  f=a.out.with_name(a.out.stem+'-%03d.xcnf'%it);E=[]
  for j,a0,b0 in missing:
   if ref>>j&1:E.extend(([a0],[b0]));
   else:E.append([-a0,-b0]);
  with f.open('x')as q:
   print('p cnf',O+len(M),len(A)+len(E)+len(X),file=q)
   for e in A+E:print(*e,0,file=q)
   for j,x in sorted(X.items()):print('x'+str(M[j] if ref>>j&1 else -M[j]),*x,0,file=q)
  try:r=subprocess.run([exe,'--maxtime',str(max(1,int(left))),'--verb','0','--sampling',','.join(map(str,range(1,O+1))),'--onlysampling','--maxsol','2000',str(f)],capture_output=True,text=True,timeout=left+2);log=r.stdout+r.stderr
  except subprocess.TimeoutExpired as e:log=(e.stdout or b'').decode()+'\n'
  G=set();sol=[];status='incomplete'
  for t in log.splitlines():
   if t.startswith('v '):
    sol.extend(map(int,t.split()[1:]));
    if sol and sol[-1]==0:
     assert len(sol)==O+1 and set(map(abs,sol[:-1]))==set(range(1,O+1));U=sum(1<<(i-1)for i in sol[:-1]if 0<i<=ru);V=sum(1<<(j-ru-1)for j in sol[:-1]if ru<j<=O);sol=[]
     assert U and V and (U,V) not in G and resid(dense(U,V))==ref;G.add((U,V))
   if t=='s UNSATISFIABLE':status='complete'
  if status=='complete':assert D<=G
  f.with_suffix('.log').open('x').write(log);F=D|G
  if a.transpose:F={(b,a)for a,b in F}
  assert F.isdisjoint(allD);allD.update(F);counts[status]+=1;R.append(dict(candidate=it,known=len(D),found=len(G),status=status,old_residue=C['residue'],origins=C.get('origins'),extra_dyads=sorted(F),log=str(f.with_suffix('.log'))));
  print(dict(pair=Z['pair'],candidate=it,known=len(D),found=len(G),status=status,elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x')as q:json.dump(dict(source=str(a.source),pair=Z['pair'],rank=len(B),transpose=a.transpose,summary=counts,runs=R,extra_dyads=sorted(allD),elapsed=time.monotonic()-start,scope='Affine GF(2) coset membership of exact rank-one dyads, using actual quadratic monomials with shared factors. A final UNSAT certifies a whole affine coset; partial rows only validate returned dyads. Observed physical dyads are independently verified in the correct cosets.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
