"""Enumerate all F2 rank-one dyads in an exact mixed-seed Dictionary span."""
from pathlib import Path
from collections import defaultdict
import argparse,json,subprocess,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=35);p.add_argument('--maxsol',type=int,default=5000);p.add_argument('--known',action='append',type=Path,default=[]);p.add_argument('--transpose',action='store_true');a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());u,v=map('uvw'.index,Z['pair']);source=Path(Z['source']);J=json.loads(source.read_bytes());n=J['n'];dim=[n[i]*n[(i+1)%3]for i in range(3)];seed=next(iter(read(source)))
 if a.transpose:u,v=v,u
 original={(t[u],t[v])for t in seed};K=set(original)
 for f in Z['sources']:
  for S in read(Path(f['file'])):K.update((t[u],t[v])for t in S if t[u] and t[v])
 for f in Z.get('augmentations',[]):
  C=json.loads(Path(f['file']).read_bytes());
  for U,V in C['extra_dyads']:K.add((V,U)if a.transpose else (U,V))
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
 for i,x in T.items(): assert all(not(x>>j&1)for j in T if j!=i)
 extra=set()
 for f in a.known:
  W=json.loads(f.read_bytes());assert W['pair']==Z['pair'];
  for U,V in W['extra_dyads']:
   if a.transpose:U,V=V,U
   assert in_span(B,dense(U,V));extra.add((U,V))
 E=K|extra;assert len(K)==Z['dictionary']
 M={j:O+i+1 for i,j in enumerate(pos(S))};A=[]
 for i in range(ru):
  for j in range(rv):
   a0,b0=i+1,ru+j+1;z=M.get(i*rv+j,0)
   if z:A.extend(([-z,a0],[-z,b0],[z,-a0,-b0]))
   else:A.append([-a0,-b0]);
 for U,V in sorted(E):A.append([-(i+1) if U>>i&1 else i+1 for i in range(ru)]+[-(ru+j+1) if V>>j&1 else ru+j+1 for j in range(rv)])
 A.append(list(range(1,ru+1)));A.append(list(range(ru+1,O+1)));X=defaultdict(list)
 for i,x in T.items():
  for j in pos(x^(1<<i)):X[j].append(M[i]);
 assert len(X)==len(M)-len(T)
 f=a.out.with_suffix('.xcnf');
 with f.open('x')as q:
  print('p cnf',O+len(M),len(A)+len(X),file=q)
  for C in A:print(*C,0,file=q)
  for j,x in sorted(X.items()):print('x'+str(-M[j]),*x,0,file=q)
 left=max(2,a.seconds-(time.monotonic()-start));exe='../astra-F/sat-local/cms/build/cryptominisat5';L=[];timeout=False
 try:r=subprocess.run([exe,'--maxtime',str(int(left)),'--verb','0','--sampling',','.join(map(str,range(1,O+1))),'--onlysampling','--maxsol',str(a.maxsol),str(f)],capture_output=True,text=True,timeout=left+4);L=r.stdout.splitlines();log=r.stdout+r.stderr
 except subprocess.TimeoutExpired as e:L=(e.stdout or b'').decode().splitlines();log='\n'.join(L)+'\n';timeout=True
 G=set();sol=[];status='incomplete'
 for t in L:
  if t.startswith('v '):
   sol.extend(map(int,t.split()[1:]));
   if sol and sol[-1]==0:
    assert len(sol)==O+1 and set(map(abs,sol[:-1]))==set(range(1,O+1));U=sum(1<<(i-1)for i in sol[:-1]if 0<i<=ru);V=sum(1<<(j-ru-1)for j in sol[:-1]if ru<j<=O);sol=[]
    assert U and V and (U,V) not in E and (U,V) not in G and in_span(B,dense(U,V));G.add((U,V));
  if t=='s UNSATISFIABLE':status='complete'
 f.with_suffix('.log').open('x').write(log)
 if a.transpose:G={(v,u)for u,v in G}
 with a.out.open('x')as q:json.dump(dict(source=str(a.source),pair=Z['pair'],rank=len(B),nonzero_coordinates=len(M),known_extra=len(extra),found=len(G),status=status,timed_out=timeout,baseline_dictionary=len(K),known_imports=list(map(str,a.known)),transpose=a.transpose,extra_dyads=sorted(G),xor_count=len(X),clauses=len(A),elapsed=time.monotonic()-start,scope='Actual F2 rank-one factors over full mixed dictionary span, via exact XOR equations for pivot-monomial column-space membership. Full factor assignments blocked incrementally; only final UNSAT certifies enumeration complete. All returned dyads independently membership-checked.'),q,indent=2);q.write('\n')
 print(dict(pair=Z['pair'],rank=len(B),fresh=len(G),status=status,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
