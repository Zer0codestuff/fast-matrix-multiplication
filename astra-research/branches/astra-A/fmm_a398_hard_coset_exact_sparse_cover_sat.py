"""Exact GF(2) cover SAT with coefficient XOR, exterior matching, and non-absorbable cores."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations
import argparse,json,subprocess,time
from fmm_a396_coset_packet_koszul import compact
from fmm_a384_dyad_dictionary_bruteforce_audit import pos,add,in_span

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=30);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());Y=[int(x,16)for x in Z['dyads']];T=[int(x,16)for x in Z['target_slices']];P=[tuple(p)for p in Z['pairs']];N=len(P);S=Z['exterior_start'];R=Z['slots']-1;U=P[S:];q=Z['quotient_dim'];Lab=[int(x,16)for x in Z['labels']]
 B={}
 for x in T:add(B,x,0)
 bases=[x for x,_ in B.values()];r=len(bases);assert r==Z['target_rank'];dim,L=compact(Y+bases);D=L[:len(Y)];T0=L[len(Y):]
 m=0
 def fresh():
  nonlocal m
  m+=1;return m
 A=[];X=[];C=[fresh()for _ in Y];V=[[fresh()for _ in range(r)]for _ in Y];J=[[]for _ in range(dim)]
 for i,d in enumerate(D):
  for k in pos(d):J[k].append(i)
 for i,z in enumerate(C):
  A += [[-x,z]for x in V[i]];A.append([-z,*V[i]])
 for row,t in enumerate(T0):
  for j,l in enumerate(J):
   x=[V[i][row]for i in l];b=(t>>j)&1
   if x:X.append((b,x))
   else:assert not b
 ext=[(i,u,v)for i,(u,v)in enumerate(U)];idx={(u,v):i for i,u,v in ext}
 reject=[{j for j,s,t in ext if u!=s and v!=t}for i,u,v in ext]
 for i,j in combinations(range(len(U)),2):
  if j not in reject[i]:A.append([-C[S+i],-C[S+j]])
 cores=set()
 for i,u,v in ext:
  for j in sorted(k for k in reject[i] if k>i):
   s,t=U[j];cross=[idx[z]for z in ((u,t),(s,v)) if z in idx]
   if not cross:cores.add((i,j));continue
   if len(cross)==1:cores.update(tuple(sorted({i,j,k}))for k in reject[cross[0]]);continue
   e0,e1=map(reject.__getitem__,cross);cores.update(tuple(sorted({i,j,k}))for k in e0&e1)
   cores.update(tuple(sorted({i,j,k,l}))for k in e0-e1 for l in e1-e0)
 used=set();Q=[];cut_count=Counter()
 for s in sorted(cores,key=lambda x:(len(x),x)):
  if any(t in used for k in range(2,len(s))for t in combinations(s,k)):continue
  used.add(s)
  if any(j not in reject[i]for i,j in combinations(s,2)):continue
  E={};F={}
  for i in s:add(E,Y[S+i],0);add(F,Lab[S+i],0)
  if len(E)!=len(s) or len(F)>q:continue
  z=fresh();Q.append(z);cut_count[len(s)]+=1
  A += [[-z,C[S+i]]for i in s]
 if Q:A.append(Q)
 else:A.append([])
 # Sinz sequential threshold; at most R globally chosen dyads.
 last=[]
 for k,x in enumerate(C):
  cur=[fresh()for _ in range(min(k+1,R))];A.append([-x,cur[0]]);
  for j,t in enumerate(last):
   A.append([-t,cur[j]])
   if j+1<len(cur):A.append([-x,-t,cur[j+1]])
   else:A.append([-x,-t])
  last=cur
 out=a.out.with_suffix('.xcnf');
 with out.open('x')as f:
  print('p cnf',m,len(A)+len(X),file=f)
  for c in A: print(*c,0,file=f)
  for b,row in X:print('x'+str(row[0] if b else -row[0]),*row[1:],0,file=f)
 left=max(2,a.seconds-int(time.monotonic()-start));exe='../astra-F/sat-local/cms/build/cryptominisat5'
 try:res=subprocess.run([exe,'--maxtime',str(left),'--verb','0',str(out)],capture_output=True,text=True,timeout=left+4);log=res.stdout+res.stderr;status={10:'sat',20:'unsat'}.get(res.returncode,'incomplete')
 except subprocess.TimeoutExpired as e:log=(e.stdout or b'').decode()+'\n';status='incomplete'
 out.with_suffix('.log').open('x').write(log);witness=None
 if status=='sat':
  S0={int(x)for l in log.splitlines()if l.startswith('v ')for x in l.split()[1:]if int(x)>0};I=[i for i,x in enumerate(C)if x in S0];B={}
  for i in I:add(B,Y[i],0)
  assert all(in_span(B,t)for t in T) and len(I)<=R;witness=I
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),candidate=Z['candidate'],dictionary=N,slots=Z['slots'],target_rank=r,ambient_rank=dim,variables=m,cnf=len(A),xors=len(X),cores=dict(cut_count),status=status,witness=witness,elapsed=time.monotonic()-start,scope='Actual target-coordinate equations for all common nonzero dictionary columns; at most t−1 occupied, exterior rows form a matching and contain a non-absorbable core. Model existence is necessary for a strict improvement, conditional on old span optimum. Returned positives checked back in ambient coordinates.'),f,indent=2);f.write('\n')
 print(dict(candidate=Z['candidate'],status=status,core_sizes=cut_count,variables=m,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
