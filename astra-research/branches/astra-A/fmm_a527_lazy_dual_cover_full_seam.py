"""Exact cover by lazy annihilator, matroid-flat and quotient-rank cuts (not dense output coefficient SAT)."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,subprocess,collections,random,time
import z3
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span
from fmm_a498_exact_offdiagonal_grade_lifts import word,ix
from fmm_a524_full_seam_packet_saturated_cover import compress,cv,xor
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal
from fmm_a492_verified_mixed_bridge_seed_generator import coeff

def null(Q,r):
 B={};
 for x in Q:
  while x:
   i=x.bit_length()-1
   if i not in B:B[i]=x;break
   x^=B[i]
 R=[];
 for j in range(r):
  if j in B:continue
  q=1<<j
  for i,t in sorted(B.items()):
   if (q&t).bit_count()&1:q^=1<<i
  R.append(q)
 return R

def lazy(D,T,k,secs,rr):
 D0,B=compress(D);r=len(D0);D=[cv(x,B)for x in D];T=[cv(x,B)for x in T];TT=eliminate(T);rt=len(TT);N=len(D);qs=[normal(x,TT)for x in D];maxq=k-rt;z=z3.Solver();Y=[z3.Bool('c'+str(i))for i in range(N)];z.add(z3.PbLe([(v,1)for v in Y],k));E=[sum(((x>>i)&1)<<j for j,x in enumerate(D))for i in range(r)];C=[sum(((x>>i)&1)<<j for j,x in enumerate(T))for i in range(r)];added=set();sc=collections.Counter();
 def neg(H,tag):
  if (H,0)not in added:z.add(z3.Or([z3.Not(Y[j])for j in ix(H)]));added.add((H,0));sc[tag]+=1
 def cut(H,L,tag):
  if (H,L)in added:return
  J=[Y[j]for j in ix(H)];
  if L==1:z.add(z3.Or(J))
  else:z.add(z3.PbGe([(v,1)for v in J],L))
  added.add((H,L));sc[tag]+=1
 for n in (1,2,3):
  for K in combinations(range(r),n):
   if xor(C[i]for i in K):
    E0=xor(E[i]for i in K)
    if E0.bit_count()<=(12 if n<3 else 8):cut(E0,1,'seed-low-dual')
 end=time.monotonic()+secs;iters=0;status='incomplete';result=None;species=collections.Counter();
 while time.monotonic()<end:
  z.set(timeout=max(1,int(1000*(end-time.monotonic()))));s=z.check();
  if s==z3.unsat:status='unsat';break
  if s!=z3.sat:break
  m=z.model();J=[i for i,v in enumerate(Y)if z3.is_true(m.eval(v,model_completion=True))];B0={};BX={};
  for j in J:
   h=add(B0,D[j],1<<j)
   if h is not None:neg(h,'independence-circuit')
   h=add(BX,qs[j],1<<j)
   if h is None and len(BX)>maxq:
    # A basis of any allowable selected set has projected rank ≤target slack.
    raw=0;G={};
    for i0 in J:
     if add(G,qs[i0],0)is None:raw|=1<<i0
     if len(G)>maxq:break
    neg(raw,'quotient-rank');break
  if len(BX)>maxq:
   iters+=1;species['over_quotient_rank']+=1;continue
  S0=eliminate(D[j]for j in J);missing=len(eliminate(normal(t,S0)for t in T));
  if not missing:
   assert all(in_span(B0,t)for t in T);status='sat';result=J;break
  H=sum(1<<j for j,v in enumerate(D)if not in_span(B0,v));cut(H,missing,'flat-rank');
  K=null([D[j]for j in J],r);Z=[]
  for h in K+[xor(rr.sample(K,n))for n in (2,3,4)if len(K)>=n for _ in range(50)]:
   if not xor(C[j]for j in ix(h)):continue
   x=xor(E[j]for j in ix(h));assert x and all(not x>>j&1 for j in J);Z.append(x)
  for x in sorted(set(Z),key=lambda p:(p.bit_count(),p))[:12]:cut(x,1,'dual-fail')
  iters+=1;species['target_fail']+=1
 return dict(status=status,result=result,dimension=r,target=rt,iterations=iters,cuts=dict(sc),species=species)

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('base',type=Path);p.add_argument('packet',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=32);a=p.parse_args();S=sorted(set(next(iter(read(a.source)))));T=sorted(set(next(iter(read(a.base)))));P=sorted(set(S)&set(T));A=sorted(set(S)-set(P));B=sorted(set(T)-set(P));assert len(A)==len(B) and len(P)+len(A)==313;X=coeff(A,49,63,63);assert X==coeff(B,49,63,63);Z=[compress([z[i]for z in A+B])for i in range(3)];d=[len(D)for D,G in Z];R=[];rr=random.Random(527);
 for name in ['wu','uv','vw']:
  i,j=map('uvw'.index,name);k=3-i-j
  if d[i]>d[j]:i,j=j,i
  X0=[tuple(cv(z[r],Z[r][1])for r in (i,k,j))for z in A];f=a.packet.with_name(a.packet.stem+f'-{name}.txt');
  with f.open()as fp:r0=subprocess.run(['tmp/fmm_a524_small_packet_rankone_complete'],stdin=fp,capture_output=True,text=True,check=True,timeout=36)
  L=r0.stdout.splitlines();assert L[-1].startswith('DONE ');D=[tuple(map(int,x.split()))for x in L[:-1]];A0=[word(u,w,d[i])for u,w in D];Y=[xor(word(u,w,d[i])for u,v,w in X0 if v>>j0&1)for j0 in range(d[k])];ans=lazy(A0,Y,len(A)-1,a.seconds,rr);ans.update(pair=name,saturation=L[-1]);
  if ans['status']=='sat':
   K={};
   for q in ans['result']:add(K,A0[q],1<<q)
   V={}
   for i0,y in enumerate(Y):
    h=0
    while y:b,c=K[(y&-y).bit_length()-1];y^=b;h^=c
    for s0 in pos(h):V[s0]=V.get(s0,0)^(1<<i0)
   X0=[]
   for b,v in V.items():
    if not v:continue
    z0=[0,0,0];u,w=D[b]
    for r,w0 in zip((i,k,j),(u,v,w)):z0[r]=xor(Z[r][0][p]for p in ix(w0));
    X0.append(z0)
   assert coeff(X0,49,63,63)==X and len(X0)<len(A);F=P+X0;out=a.out.with_name(a.out.stem+f'-{name}-BINARY-RANK{len(F)}.json');
   with out.open('x')as fp:json.dump(dict(n=[7,7,9],m=len(F),**{c:[[zz[r]>>p&1 for p in range([49,63,63][r])]for zz in F]for r,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n');
   ans['witness']=str(out)
  R.append(ans);print(ans,flush=True)
  if ans['status']=='sat':break
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=str(a.base),packet=len(A),modes=d,results=R,scope='Independent lazy SAT with only dyad selection variables. All learned cuts are necessary for an independent short target span: dependence circuits can be excluded WLOG, quotient rank ≤slack, and a dual/flat separation forces enough selected columns outside a failed span. Returns exact verified witness or scoped UNSAT, with bounded timeouts explicitly incomplete.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
