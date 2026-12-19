"""SAT crossing test with thousands of pure rectangle atoms represented implicitly."""
from pathlib import Path
from collections import defaultdict,Counter
import argparse,json,subprocess,time
from fmm_a384_dyad_dictionary_bruteforce_audit import pos,add,in_span

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=35);p.add_argument('--maxsol',type=int,default=3000);p.add_argument('--transpose',action='store_true');a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());u,v=map('uvw'.index,Z['pair']);ru,rv=Z['factor_dims'][u],Z['factor_dims'][v];R=[int(r,16)for r in Z['residual_basis']];C=[(tuple(U),tuple(V))for U,V in Z['rectangles']];
 if a.transpose:
  R=[sum(1<<((k%rv)*ru+k//rv)for k in pos(x))for x in R];ru,rv=rv,ru;C=[(V,U)for U,V in C]
 O=ru+rv
 def flat(x,y):return sum(y<<(i*rv)for i in pos(x))
 def construct(rows):
  B={}
  for x in rows:add(B,x,0)
  return B
 def reduced(B):
  T={}
  for i in sorted(B,reverse=True):
   x=B[i][0];
   for j,z in T.items():
    if x>>j&1:x^=z
   T[i]=x
  return T
 def red(T,x):
  for j,z in T.items():
   if x>>j&1:x^=z
  return x
 C0=[[flat(o,e)for o in U for e in V]for U,V in C];B=construct(R+[y for X in C0 for y in X]);B0=construct(R);assert len(B)==Z['total_span'] and len(B0)==Z['residual_span'] and Z['core_residual_overlap']==0;T=reduced(B);T0=reduced(B0);Q=construct([red(T0,x)for y in C0 for x in y]);assert len(Q)==len(B)-len(B0)
 support=0
 for x in T.values():support|=x
 S={j:O+i+1 for i,j in enumerate(pos(support))};N=O+len(S);A=[];X=[];
 def fresh():
  nonlocal N
  N+=1;return N
 def parity(vs):
  if not vs:return 0
  if len(vs)==1:return vs[0]
  i=fresh();X.append([i,*vs]);return i
 for i in range(ru):
  for j in range(rv):
   a0,b0=i+1,ru+j+1;z=S.get(i*rv+j,0)
   if z:A.extend(([-z,a0],[-z,b0],[z,-a0,-b0]))
   else:A.append([-a0,-b0]);
 for j in S:
  if j not in T:X.append([S[j],*[S[i]for i,x in T.items()if x>>j&1]])
 for U,V in C:
  D=[]
  for H,d,shift in ((U,ru,0),(V,rv,ru)):
   T1=reduced(construct(H));
   for j in range(d):
    if j not in T1:D.append(parity([j+1+shift,*[i+1+shift for i,w in T1.items()if w>>j&1]]))
  assert all(D);A.append(D)
 D=[]
 for j in Q:
  n=parity(([S[j]]if j in S else [])+[S[i]for i,x in T0.items()if i in S and x>>j&1]);
  if n:D.append(n)
 assert D;A.append(D);A.append(list(range(1,ru+1)));A.append(list(range(ru+1,O+1)));f=a.out.with_suffix('.xcnf');
 with f.open('x')as fp:
  print('p cnf',N,len(A)+len(X),file=fp)
  for l in A: print(*l,0,file=fp)
  for l in X:print('x'+str(-l[0]),*l[1:],0,file=fp)
 left=max(2,a.seconds-int(time.monotonic()-start));exe='../astra-F/sat-local/cms/build/cryptominisat5'
 try:r=subprocess.run([exe,'--maxtime',str(left),'--verb','0','--sampling',','.join(map(str,range(1,O+1))),'--onlysampling','--maxsol',str(a.maxsol),str(f)],capture_output=True,text=True,timeout=left+4);log=r.stdout+r.stderr
 except subprocess.TimeoutExpired as e:log=(e.stdout or b'').decode()+'\n'
 f.with_suffix('.log').open('x').write(log);F=set();values=[];status='incomplete';Rb=[(construct(U),construct(V))for U,V in C];coreM=construct([x for Y in C0 for x in Y]);rank_modes=Counter()
 for l in log.splitlines():
  if l.startswith('v '):
   values.extend(map(int,l.split()[1:]));
   if values and values[-1]==0:
    assert len(values)==O+1 and set(map(abs,values[:-1]))==set(range(1,O+1));x=sum(1<<(j-1)for j in values[:-1]if 0<j<=ru);y=sum(1<<(j-ru-1)for j in values[:-1]if ru<j<=O);values=[];z=flat(x,y)
    assert x and y and (x,y)not in F and in_span(B,z)and not in_span(B0,z)and all(not(in_span(u0,x)and in_span(v0,y))for u0,v0 in Rb);F.add((x,y));rank_modes['between_cores'if in_span(coreM,z)else'core_residual']+=1
  if l=='s UNSATISFIABLE':status='complete'
 if a.transpose:F={(y,x)for x,y in F}
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),pair=Z['pair'],transpose=a.transpose,span_rank=len(B),residual_span=len(B0),models=len(F),classes=rank_modes,status=status,extra_dyads=sorted(F),elapsed=time.monotonic()-start,scope='Enumerates actual rank-one atoms in the enlarged total pair span that are neither in any of four known pure rectangles nor in the exact residual span. Each pure rectangle is excluded by a linear-factor nonmembership condition, not by explicitly blocking its thousands of atoms. Arbitrary potential crossing solutions checked in raw coordinates; only terminal UNSAT makes this census complete.'),fp,indent=2);fp.write('\n')
 print(dict(pair=Z['pair'],models=len(F),classes=rank_modes,status=status,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
