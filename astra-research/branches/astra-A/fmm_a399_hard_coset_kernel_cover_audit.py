"""Independent exact support-cover SAT: column kernel and direct anti-anchor clauses."""
from pathlib import Path
from itertools import combinations
import argparse,json,subprocess,time
from fmm_a384_dyad_dictionary_bruteforce_audit import pos,add,in_span
from fmm_a396_coset_packet_koszul import compact

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=35);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());Y=[int(x,16)for x in Z['dyads']];T=[int(x,16)for x in Z['target_slices']];P=[tuple(p)for p in Z['pairs']];N=len(P);S=Z['exterior_start'];R=Z['slots']-1;U=P[S:];uu,vv=map('uvw'.index,Z['pair']);ww=3-uu-vv
 def xor_vect(L):
  x=0
  for y in L:x^=y
  return x
 r,WW=compact([q[ww]for q in Z['baseline_terms']]);assert r==Z['target_rank'];Q={(q[uu],q[vv]):w for q,w in zip(Z['baseline_terms'],WW)};W=[Q.get(j,0)for j in P];B={};K=[]
 for i in reversed(range(N)):
  x=Y[i];h=1<<i
  while x:
   k=x.bit_length()-1
   if k not in B:B[k]=(x,h);break
   y,t=B[k];x^=y;h^=t
  if x==0:assert xor_vect(Y[j]for j in pos(h))==0;K.append(h)
 assert len(B)+len(K)==N
 m=0
 def fresh():
  nonlocal m
  m+=1;return m
 A=[];X=[];C=[fresh()for _ in Y];V=[[fresh()for _ in range(r)]for _ in Y];G=[[fresh()for _ in range(r)]for _ in K];L=[[]for _ in Y]
 for j,h in enumerate(K):
  for i in pos(h):L[i].append(j)
 for i,z in enumerate(C):
  A += [[-x,z]for x in V[i]];A.append([-z,*V[i]])
  for j,l in enumerate(V[i]):X.append(((W[i]>>j)&1,[l]+[G[h][j]for h in L[i]]))
 # For each possible anchor, require a chosen exterior dyad disjoint from it.
 for u,v in U:
  A.append([C[S+i]for i,(s,t)in enumerate(U)if s!=u and t!=v])
 # In an exterior-count-minimal strict improvement, selected exterior dyads are a matching.
 for i,j in combinations(range(len(U)),2):
  if U[i][0]==U[j][0] or U[i][1]==U[j][1]:A.append([-C[S+i],-C[S+j]])
 # Deterministic cardinality implication. This auxiliary network introduces no extra restrictions.
 last=[]
 for k in reversed(range(N)):
  x=C[k];cur=[fresh()for _ in range(min(N-k,R))];A.append([-x,cur[0]]);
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
  S0={int(x)for l in log.splitlines()if l.startswith('v ')for x in l.split()[1:]if int(x)>0};I=[i for i,x in enumerate(C)if x in S0];B0={}
  for i in I:add(B0,Y[i],0)
  assert all(in_span(B0,t)for t in T) and len(I)<=R;witness=I
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),candidate=Z['candidate'],dictionary=N,slots=Z['slots'],target_rank=r,ambient_rank=len(B),nullity=len(K),variables=m,cnf=len(A),xors=len(X),status=status,witness=witness,elapsed=time.monotonic()-start,scope='Independent high-pivot reverse column-kernel description. Every model gives coefficient rows through the full exact homogeneous kernel plus original particular solution. Anti-anchor constraints are direct clauses for each possible anchor, not core enumeration. Matching is WLOG for a shortest strict improvement.'),f,indent=2);f.write('\n')
 print(dict(candidate=Z['candidate'],status=status,variables=m,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
