"""Global exact mod-4 check allowing *all* even corrections, including new support."""
from pathlib import Path
from itertools import product
import argparse,json,subprocess,time
import numpy as np

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=32);p.add_argument('--digits',type=int,default=1);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());n=Z['n'];m=Z['m'];X=[np.array(Z[k],dtype=np.int64)for k in 'uvw'];T=[x&1 for x in X];dim=[x.shape[1]for x in T];L=sum(dim);N=L*m;off=[0,dim[0],dim[0]+dim[1]];D=[[np.flatnonzero(c).tolist()for c in t]for t in T];
 expected=np.zeros(dim,dtype=np.int64)
 for i,j,k in product(*(range(d)for d in n)):expected[i*n[1]+j,j*n[2]+k,k*n[0]+i]=1
 assert all(np.array_equal(x,t)for x,t in zip(X,T));E=[[]for _ in range(expected.size)];
 def var(j,k,i):return 1+L*j+off[k]+i
 for j in range(m):
  for k in range(3):
   u,v=(k+1)%3,(k+2)%3
   for i,z,b in product(D[u][j],D[v][j],range(dim[k])):
    q=[0,0,0];q[u]=i;q[v]=z;q[k]=b;E[(q[0]*dim[1]+q[1])*dim[2]+q[2]].append(var(j,k,b));
 results=[]
 for digit in range(1,a.digits+1):
  h=1<<digit;C=np.einsum('ri,rj,rk->ijk',*X,optimize=False);delta=expected-C;assert not np.any(delta%(h));rhs=(delta.ravel()//h)&1
  P=list(range(N+1));V=[0]*(N+1)
  def find(x):
   if P[x]==x:return x,0
   p,s=find(P[x]);V[x]^=s;P[x]=p;return p,V[x]
  def join(a,b,c):
   u,z=find(a);v,w=find(b);d=z^w^c
   if u==v:return -1 if d else 0
   if u>v:u,v=v,u
   P[v]=u;V[v]=d;return 1
  def small(L,b):
   A=set()
   for j in L:
    v,p=find(j);b^=p
    if not v:continue
    if v in A:A.remove(v)
    else:A.add(v)
   return sorted(A),b
  Q=[(u,int(b))for u,b in zip(E,rhs)if u or b];status=None;conflict=False;rec=[];i=0
  for rep in range(40):
   D0=[];changes=0
   for i,(u,b)in enumerate(Q):
    v,c=small(u,b)
    if not v:
     if c:conflict=True;break
     continue
    if len(v)==1:r=join(v[0],0,c)
    elif len(v)==2:r=join(v[0],v[1],c)
    else:D0.append((v,c));continue
    if r<0:conflict=True;break
    changes+=r
   Q=D0;rec.append([rep,changes,len(Q)]);
   if conflict:status='unsat-affine-preprocessing';break
   if not changes:break
   if time.monotonic()-start>a.seconds:status='incomplete-affine-preprocessing';break
  if conflict or status:
   results.append(dict(digit=digit,status=status,affine_passes=rec));break
  Q=[small(u,b)for u,b in Q];roots=sorted({find(i)[0]for i in range(1,N+1)}-{0});M={j:k for k,j in enumerate(roots,1)};f=a.out.with_name(a.out.stem+f'-mod{2*h}.xcnf');
  with f.open('x')as fp:
   print('p cnf',len(roots),len(Q),file=fp)
   for u,b in Q:
    if not u:
     if b:print(0,file=fp)
     continue
    print('x'+str(M[u[0]] if b else -M[u[0]]),*[M[v]for v in u[1:]],0,file=fp)
  left=max(2,a.seconds-int(time.monotonic()-start));exe='../astra-F/sat-local/cms/build/cryptominisat5'
  try:r=subprocess.run([exe,'--maxtime',str(left),'--verb','0',str(f)],capture_output=True,text=True,timeout=left+4);log=r.stdout+r.stderr;status={10:'sat',20:'unsat'}.get(r.returncode,'incomplete')
  except subprocess.TimeoutExpired as e:log=(e.stdout or b'').decode()+'\n';status='incomplete'
  f.with_suffix('.log').open('x').write(log);witness=None
  if status=='sat':
   vals={int(v)for l in log.splitlines()if l.startswith('v ')for v in l.split()[1:]if int(v)>0};
   def sol(i):
    j,c=find(i);return int(M.get(j,0)in vals)^c
   V0=[np.array([[sol(var(j,k,i))for i in range(dim[k])]for j in range(m)],dtype=np.int64)for k in range(3)];assert all((sum(sol(i)for i in u)&1)==b for u,b in zip(E,rhs));X=[x+h*v for x,v in zip(X,V0)];C2=np.einsum('ri,rj,rk->ijk',*X,optimize=False);assert not np.any((C2-expected)%(2*h));
   q=a.out.with_name(a.out.stem+f'-MOD{2*h}.json');
   with q.open('x')as fp:json.dump(dict(n=n,m=m,modulus=2*h,**{k:x.tolist()for k,x in zip('uvw',X)}),fp,separators=(',',':'));fp.write('\n')
   witness=str(q)
  results.append(dict(digit=digit,status=status,rows=len(Q),roots=len(roots),affine_passes=rec,witness=witness,elapsed=time.monotonic()-start));
  if status!='sat':break
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),results=results,scope='Every entry of every factor may receive an even correction; fixed binary support refers ONLY to mod-2 reduction. Derivative equation J δ=(target−current)/2^d mod2 is exact. Affine parity aliases only consume implied one- or two-variable equations. Positive solutions independently verify the full integer-expanded tensor modulo 2^(d+1). Mod4 satisfiable is not an integer lift.'),f,indent=2);f.write('\n')
 print(dict(source=str(a.source),results=results,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
