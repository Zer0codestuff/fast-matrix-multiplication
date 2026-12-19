"""Exact rank-cover SAT for two saturated exterior directions via affine Segre stars."""
from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
import argparse,json,subprocess,time
from fmm_a384_dyad_dictionary_bruteforce_audit import pos,add,in_span,read
from fmm_a396_coset_packet_koszul import compact

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=45);p.add_argument('--keep-rank',action='store_true');p.add_argument('--all-classes',action='store_true');p.add_argument('--force-classes',type=int,nargs='*',default=[]);p.add_argument('--grade',choices=['any','zero','nonzero'],default='any');a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());Y=[int(x,16)for x in Z['dyads']];T=[int(x,16)for x in Z['target_slices']];P=[tuple(p)for p in Z['pairs']];N=len(P);S=Z['exterior_start'];R=Z['slots']-(0 if a.keep_rank else 1);U=P[S:];uu,vv=map('uvw'.index,Z['pair']);rv=Z['dims'][vv];ww=3-uu-vv
 def dense(pair):return sum(pair[1]<<(i*rv)for i in pos(pair[0]))
 mods=[];model_dict=[];begin=S
 for grade,sz in enumerate(Z['coset_sizes']):
  U=P[begin:begin+sz];begin+=sz;vcandidates=sorted({(0,u) for u,v in U}|{(1,v) for u,v in U});centers=None
  for num in range(1,6):
   centers=next((c for c in combinations(vcandidates,num) if all((0,u)in c or (1,v)in c for u,v in U)),None)
   if centers:break
  assert centers
  for axis,center in centers:
   W=sorted(p[1-axis]for p in U if p[axis]==center);ref=W[0];B={};A=[]
   for w in W:
    x=ref^w
    if add(B,x,0)is None:A.append(x)
   D={ref:0}
   for j,x in enumerate(A):D.update({x^k:h^(1<<j)for k,h in D.copy().items()})
   assert sorted(D)==W
   def atom(o0):return dense((center,o0)if axis==0 else (o0,center))
   mods.append((grade,axis,center,ref,A,D,atom(ref),[atom(h)for h in A]));model_dict.append(dict(grade=grade,axis=axis,center=center,ref=ref,dimension=len(A),size=len(W)))
 assert begin==N
 H={}
 for x in T:add(H,x,0)
 bases=[x for x,_ in H.values()];r=len(bases);assert r==Z['target_rank'];allA=Y[:S]+[y for e in mods for y in [e[6]]+e[7]];dim,L=compact(allA+bases);D=L[:S];T0=L[len(allA):];R0=[];ix=S
 for e in mods:
  k=len(e[4]);R0.append(L[ix:ix+k+1]);ix+=k+1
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
 shared=[fresh()for _ in range(r)];
 for j in range(r):
  for k in range(3):X.append((0,[shared[j]]+[W[i][j]for i,e in enumerate(mods)if e[0]==k]));
 if a.grade=='zero':A.extend([-x]for x in shared)
 if a.grade=='nonzero':A.append(shared)
 # The old pair-only proof forces at least one member of the new third coset in any short cover.
 if not a.keep_rank:A.append([G[i]for i,e in enumerate(mods)if e[0]==2]);
 if a.keep_rank and not a.all_classes and not a.force_classes:A.append(G);
 for grade0 in (sorted(set(e[0]for e in mods))if a.all_classes else a.force_classes):A.append([G[i]for i,e in enumerate(mods)if e[0]==grade0])
 for i,e in enumerate(mods):
  H0=[fresh()for _ in e[4]];J.append(H0);V.append(W[i]);D.append(R0[i][0])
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
  for i,(grade,axis,center,ref,d,e,r0,zz)in enumerate(mods):
   if G[i]not in S0:continue
   v=ref
   for j,x in enumerate(J[i]):
    if x in S0:v^=d[j]
   p0=(center,v)if axis==0 else (v,center);assert p0 in P[S:];I0.append(P.index(p0));
  B={}
  for i in set(I0):add(B,Y[i],1<<i)
  assert all(in_span(B,t)for t in T) and len(I0)<=R;
  master=next(iter(read(Path('FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json'))));excl=set(map(tuple,Z['baseline_terms']));NT=[q for q in master if tuple(q)not in excl];assert len(NT)==len(master)-Z['slots'];
  weights={}
  for wi,x0 in enumerate(T):
   x=x0;h=0
   while x:
    b,pp=B[(x&-x).bit_length()-1];x^=b;h^=pp
   for j in pos(h):weights[j]=weights.get(j,0)^(1<<wi)
  for i,x in weights.items():
   if x:
    z=[0]*3;z[uu],z[vv]=P[i];z[ww]=x;NT.append(z)
  assert len(NT)<=len(master)-(0 if a.keep_rank else 1)
  def tensor(Q):
   Y0=[0]*Z['dims'][ww]
   for t0 in Q:
    d0=dense((t0[uu],t0[vv]));
    for i in pos(t0[ww]):Y0[i]^=d0
   return Y0
  assert tensor(NT)==tensor(master)
  n0=Z['n'];f=a.out.with_name(a.out.stem+f'-BINARY-RANK{len(NT)}.json');
  with f.open('x')as fp:json.dump(dict(n=n0,m=len(NT),**{c:[[z[i]>>j&1 for j in range(Z['dims'][i])]for z in NT]for i,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n')
  witness=dict(path=str(f),rank=len(NT),indices=I0)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),candidate=Z['candidate'],keep_rank=a.keep_rank,require_all_classes=a.all_classes,force_classes=a.force_classes,grade=a.grade,groups=model_dict,dictionary=N,slots=Z['slots'],target_rank=r,ambient_rank=dim,variables=m,cnf=len(A),xors=len(X),status=status,witness=witness,elapsed=time.monotonic()-start,scope='Every exterior atom belongs to a verified complete affine star. In a shortest cover with minimum exterior count the atoms in each coset are a matching, since their same-star differences are inside S. One affine parameter vector per star suffices. Shared outside quotient equation says sums of opposite-mode coefficient words in the three nonzero classes coincide. The previously excluded original pair-only cover forces at least one atom of the new class. Any positive is reexpanded to the full binary multiplication tensor.'),f,indent=2);f.write('\n')
 print(dict(candidate=Z['candidate'],status=status,grade=a.grade,stars=len(mods),variables=m,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
