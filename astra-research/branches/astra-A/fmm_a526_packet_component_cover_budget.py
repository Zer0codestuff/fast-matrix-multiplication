"""Before global SAT, factor the verified 35-term seam packet pair-span dictionary by its matroid direct sums."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,subprocess,collections,random,math,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span
from fmm_a498_exact_offdiagonal_grade_lifts import word,ix
from fmm_a524_full_seam_packet_saturated_cover import compress,cv,xor,solve
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal
from fmm_a492_verified_mixed_bridge_seed_generator import coeff

def matroid(P):
 B={};D=list(range(len(P)));
 def root(x):
  while x!=D[x]:x=D[x]
  return x
 for i,x in enumerate(P):
  h=add(B,x,1<<i)
  if h is not None:
   assert h>>i&1
   for j in pos(h):D[root(j)]=i
 C=collections.defaultdict(list)
 for j in range(len(P)):C[root(j)].append(j)
 return C

def flags(D,T,shape,k,deadline,limit):
 a,c,b=shape;A=eliminate(T);r=len(A);n=len(eliminate(D));g=k-r;R=collections.defaultdict(list)
 for i,d in enumerate(D):R[normal(d,A)].append(i)
 labels=sorted(set(R)-{0});calls=0;seen=set();testcount=0
 if g<0:return 'unsat-flattening',None,0
 for P in combinations(labels,g):
  if calls>=limit or (calls%64==0 and time.monotonic()>deadline):return 'incomplete',None,calls
  calls+=1;G={0};bad=False
  for z in P:
   if z in G:bad=True;break
   G|={z^x for x in G}
  if bad:continue
  H=frozenset(G)
  if H in seen:continue
  seen.add(H);
  L=[i for j in H for i in R.get(j,[])];
  if len(L)<r+g:continue
  B={};I=[]
  for i in L:
   if add(B,D[i],0)is None:I.append(i)
  if len(B)!=r+g:continue
  assert all(in_span(B,t)for t in T);return 'found',I,calls
 return 'unsat-flags',None,calls

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('base',type=Path);p.add_argument('inputs',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=10);a=p.parse_args();S=sorted(set(next(iter(read(a.source)))));T=sorted(set(next(iter(read(a.base)))));P=sorted(set(S)&set(T));A=sorted(set(S)-set(P));B=sorted(set(T)-set(P));assert len(A)==len(B) and len(P)+len(A)==313;X=coeff(A,49,63,63);assert X==coeff(B,49,63,63);Z=[compress([z[i]for z in A+B])for i in range(3)];d=[len(D)for D,G in Z];R=[];print('packet',len(A),d,flush=True)
 for name in ['wu','uv','vw']:
  i,j=map('uvw'.index,name);k=3-i-j
  if d[i]>d[j]:i,j=j,i
  X0=[tuple(cv(z[r],Z[r][1])for r in (i,k,j))for z in A];D0={(u,w):v for u,v,w in X0};assert len(D0)==len(A);f=a.inputs.with_name(a.inputs.stem+f'-{name}.txt');
  with f.open()as fp:rr=subprocess.run(['tmp/fmm_a524_small_packet_rankone_complete'],stdin=fp,capture_output=True,text=True,check=True,timeout=36)
  L=rr.stdout.splitlines();assert L[-1].startswith('DONE ');D=[tuple(map(int,x.split()))for x in L[:-1]];T0=[word(u,w,d[i])for u,w in D];assert set(D)>=set(D0);C=matroid(T0);data=[];getw=None
  for q,Q in sorted(C.items(),key=lambda z:len(z[1])):
   D2=[D[t]for t in Q];Z0=[T0[t]for t in Q];B0=[(u,D0[u,w],w)for u,w in D2 if (u,w)in D0];
   t=len(B0);S0=[xor(word(u,w,d[i])for u,v,w in B0 if v>>p&1)for p in range(d[k])];r=len(eliminate(S0));m=len(eliminate(Z0));g=t-1-r;ns=len(D2);rank_needed=t-1;status='unsat-flattening';w=None;called=0;
   if r<t:
    if g<=5:
     status,I,called=flags(Z0,S0,(d[i],d[k],d[j]),rank_needed,time.monotonic()+min(8,a.seconds),2000000)
     if I is not None:
      H={};
      for ix0 in I:add(H,Z0[ix0],1<<ix0)
      V={}
      for p,y in enumerate(S0):
       h=0
       while y:b,c=H[(y&-y).bit_length()-1];y^=b;h^=c
       for t0 in pos(h):V[t0]=V.get(t0,0)^(1<<p)
      w=[(D2[j][0],v,D2[j][1])for j,v in V.items() if v];
    if status=='unsat-flattening' or status=='incomplete':
     F=a.out.with_name(a.out.stem+f'-{name}-{q:03d}.json');ans=solve(D2,B0,[d[i],d[j],d[k]],F,a.seconds,rank_needed);status=ans['status'];w=ans.get('scheme');
   data.append(dict(component=q,atoms=ns,pair_rank=m,baseline=t,target_rank=r,degree=g,rank_status=status,flags_visited=called))
   if w is not None:
    Q0=[tuple(cv(z[r],Z[r][1])for r in (i,k,j))for z in A if (cv(z[i],Z[i][1]),cv(z[j],Z[j][1]))not in set(D2)]+w;
    assert coeff(Q0,d[i],d[k],d[j])==coeff(X0,d[i],d[k],d[j]) and len(Q0)<len(A);Y=[]
    for z in Q0:
     t=[0,0,0]
     for y,p0 in zip(z,(i,k,j)):t[p0]=xor(Z[p0][0][b]for b in ix(y));
     Y.append(tuple(t))
    assert coeff(Y,49,63,63)==X;Y=P+Y;f0=a.out.with_name(a.out.stem+f'-{name}-BINARY-RANK{len(Y)}.json');
    with f0.open('x')as fp:json.dump(dict(n=[7,7,9],m=len(Y),**{c:[[zz[r]>>p&1 for p in range([49,63,63][r])]for zz in Y]for r,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n');
    getw=str(f0);break
  print(name,len(D),len(C),[(z['atoms'],z['baseline'],z['target_rank'],z['rank_status'])for z in data],flush=True);R.append(dict(pair=name,components=data,saturation=L[-1],witness=getw));
  if getw:break
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=str(a.base),packet=len(A),modes=d,results=R,scope='Exhaustively saturated pair dictionaries decomposed by fundamental-circuit connectivity, so target projections and cover budgets split without independence assumptions. Bounded exact quotient flags/enumeration and SAT; timeouts explicitly incomplete.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
