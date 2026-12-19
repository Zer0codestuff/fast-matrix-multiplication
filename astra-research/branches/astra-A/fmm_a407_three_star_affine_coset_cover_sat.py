"""Three-ruling affine parameterization of an entire hard coset (only 12 input bits)."""
from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
import argparse,json,subprocess,time
from fmm_a384_dyad_dictionary_bruteforce_audit import pos,add,in_span
from fmm_a396_coset_packet_koszul import compact

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=35);p.add_argument('--exact-stars',type=int,choices=[2,3]);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());Y=[int(x,16)for x in Z['dyads']];T=[int(x,16)for x in Z['target_slices']];P=[tuple(p)for p in Z['pairs']];N=len(P);S=Z['exterior_start'];R=Z['slots']-1;U=P[S:];uu,vv=map('uvw'.index,Z['pair']);rv=Z['dims'][vv]
 def dense(pair):return sum(pair[1]<<(i*rv)for i in pos(pair[0]))
 vcandidates=sorted({(0,u) for u,v in U}|{(1,v) for u,v in U});centers=next(c for c in combinations(vcandidates,3)if all((0,u)in c or (1,v)in c for u,v in U));mods=[];model_dict=[]
 for axis,center in centers:
  W=sorted(p[1-axis]for p in U if p[axis]==center);ref=W[0];B={};A=[]
  for w in W:
   x=ref^w
   if add(B,x,0)is None:A.append(x)
  D={ref:0}
  for j,x in enumerate(A):D.update({x^k:h^(1<<j)for k,h in D.copy().items()})
  assert sorted(D)==W
  def atom(o0):return dense((center,o0)if axis==0 else (o0,center))
  mods.append((axis,center,ref,A,D,atom(ref),[atom(h)for h in A]));model_dict.append(dict(axis=axis,center=center,ref=ref,dimension=len(A),size=len(W)))
 H={}
 for x in T:add(H,x,0)
 bases=[x for x,_ in H.values()];r=len(bases);assert r==Z['target_rank'];allA=Y[:S]+[y for e in mods for y in [e[5]]+e[6]];dim,L=compact(allA+bases);D=L[:S];T0=L[len(allA):];R0=[];ix=S
 for e in mods:
  k=len(e[3]);R0.append(L[ix:ix+k+1]);ix+=k+1
 assert ix==len(allA)
 m=0
 def fresh():
  nonlocal m
  m+=1;return m
 A=[];X=[];C=[fresh()for _ in D];V=[[fresh()for _ in range(r)]for _ in D];G=[fresh()for _ in mods];W=[[fresh()for _ in range(r)]for _ in mods];J=[]
 for i,z in enumerate(C):
  A += [[-x,z]for x in V[i]];A.append([-z,*V[i]])
 for i,z in enumerate(G):
  A += [[-x,z]for x in W[i]];A.append([-z,*W[i]])
 for j in range(r):X.append((0,[W[i][j]for i in range(len(G))]))
 for i,e in enumerate(mods):
  H0=[fresh()for _ in e[3]];J.append(H0);V.append(W[i]);D.append(R0[i][0])
  for k,h in enumerate(H0):
   z=[fresh()for _ in range(r)];
   for s,p0 in enumerate(z):A.extend(([-p0,h],[-p0,W[i][s]],[p0,-h,-W[i][s]]))
   V.append(z);D.append(R0[i][k+1])
 Terms=[[]for _ in range(dim)]
 for i,z in enumerate(D):
  for j in pos(z):Terms[j].append(i)
 for i,t in enumerate(T0):
  for j,l in enumerate(Terms):
   v0=[V[k][i]for k in l];b=(t>>j)&1
   if v0:X.append((b,v0))
   else:assert not b
 cache={}
 for anc in U:
  clause=[]
  for i,(axis,center,ref,d,e,r0,zz)in enumerate(mods):
   if anc[axis]==center:continue
   y=anc[1-axis];h=e.get(y)
   if h is None:clause.append(G[i]);continue
   z=cache.get((i,h))
   if z is None:
    z=fresh();cache[i,h]=z;A.append([-z,G[i]]);A.append([-z,*[-x if h>>q&1 else x for q,x in enumerate(J[i])]])
   clause.append(z)
  A.append(clause)
 if a.exact_stars==2:A += [[-x for x in G],*[[G[i],G[j]]for i,j in combinations(range(3),2)]]
 if a.exact_stars==3:A += [[x]for x in G]
 # Include each used star once, independent of how many parameter bits are set.
 C+=G;last=[]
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
  S0={int(x)for l in log.splitlines()if l.startswith('v ')for x in l.split()[1:]if int(x)>0};I=[i for i in range(S)if C[i]in S0];I0=list(I)
  for i,(axis,center,ref,d,e,r0,zz)in enumerate(mods):
   if G[i]not in S0:continue
   v=ref
   for j,x in enumerate(J[i]):
    if x in S0:v^=d[j]
   p0=(center,v)if axis==0 else (v,center);assert p0 in U;I0.append(P.index(p0));
  B={}
  for i in I0:add(B,Y[i],0)
  assert all(in_span(B,t)for t in T) and len(I0)<=R;witness=I0
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),candidate=Z['candidate'],exact_stars=a.exact_stars,groups=model_dict,dictionary=N,slots=Z['slots'],target_rank=r,ambient_rank=dim,variables=m,cnf=len(A),xors=len(X),status=status,witness=witness,elapsed=time.monotonic()-start,scope='Every exterior atom belongs to one of three complete affine star families. Any shortest cover minimal in exterior count has matching exterior support, hence at most one atom per assigned star. Affine parameters determine each chosen dyad exactly; three output words sum to zero. Anti-anchor clauses enforce non-absorbability. Star-occupancy cases 2 and 3 together exhaust an improving cover.'),f,indent=2);f.write('\n')
 print(dict(candidate=Z['candidate'],status=status,stars=a.exact_stars,variables=m,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
