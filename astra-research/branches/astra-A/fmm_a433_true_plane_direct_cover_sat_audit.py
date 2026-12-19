"""Independent ambient cover SAT for the two hard fully saturated exterior planes."""
from pathlib import Path
from itertools import combinations
import argparse,json,subprocess,time
from fmm_a384_dyad_dictionary_bruteforce_audit import pos,add,in_span

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=35);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());Y=[int(x,16)for x in Z['dyads']];T=[int(x,16)for x in Z['target_slices']];P=[tuple(p)for p in Z['pairs']];N=len(P);S=Z['exterior_start'];R=Z['slots']-1;U=P[S:];
 G=[];j=S
 for k in Z['coset_sizes']:G.append(list(range(j,j+k)));j+=k
 assert j==N
 B={};
 for x in T:add(B,x,0)
 bases=[v for v,h in B.values()];r=len(bases);assert r==Z['target_rank'];
 # Full ambient formula: no factorized candidate stars, no row elimination of target constraints.
 J={}
 for i,d in enumerate(Y):
  for k in pos(d):J.setdefault(k,[]).append(i)
 m=0
 def fresh():
  nonlocal m
  m+=1;return m
 A=[];X=[];C=[fresh()for _ in Y];V=[[fresh()for _ in range(r)]for _ in Y];
 for i,z in enumerate(C):
  A += [[-x,z]for x in V[i]];A.append([-z,*V[i]])
 for i,t in enumerate(bases):
  for j,l in J.items():X.append(((t>>j)&1,[V[k][i]for k in l]))
 # Same-coset matching follows from exterior-count minimality, as can independently be removed.
 for Q in G:
  for i,j in combinations(Q,2):
   if P[i][0]==P[j][0] or P[i][1]==P[j][1]:A.append([-C[i],-C[j]])
 if len(G)==3:
  for i in range(r):
   for k in (0,1): X.append((0,[V[j][i]for j in G[k]+G[2]]))
  A.append([C[j]for j in G[2]])
 else:assert not G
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
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),candidate=Z['candidate'],dictionary=N,slots=Z['slots'],target_rank=r,variables=m,cnf=len(A),xors=len(X),status=status,witness=witness,elapsed=time.monotonic()-start,scope='Independent full ambient XOR rows with one coefficient word for every literal rank-one dyad; no star parameterization and no compressed coordinates. If a shortest improving cover uses multiple same-coset dyads sharing a factor, replace one by its inside rank-one difference and decrement exterior count. At least one new third-coset atom is necessary by the prior exact named-pair proof.'),f,indent=2);f.write('\n')
 print(dict(candidate=Z['candidate'],status=status,variables=m,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
