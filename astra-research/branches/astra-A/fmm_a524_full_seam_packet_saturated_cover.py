"""Complete rank-one closure in the alternate 35-packet pair spans, and exact rank34 cover trial."""
from pathlib import Path
from itertools import product
import argparse,json,subprocess,collections,random
from fmm_a384_dyad_dictionary_bruteforce_audit import read
from fmm_a498_exact_offdiagonal_grade_lifts import word,ix
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal
from fmm_a500_exact_macro_grade_dictionary_cover import bx,coordinates,atmost
from fmm_a489_three_bridge_all_native_pair_cards_sat import Cnf
from fmm_a492_verified_mixed_bridge_seed_generator import coeff

def xor(xs):
 c=0
 for x in xs:c^=x
 return c

def compress(X):
 B={};D=[]
 for a in X:
  x=a;c=0
  while x:
   i=x.bit_length()-1
   if i not in B:B[i]=(x,1<<len(D));D.append(x);break
   b,k=B[i];x^=b;c^=k
 return D,B

def cv(x,A):
 y=0
 while x:
  i=x.bit_length()-1;b,k=A[i];x^=b;y^=k
 return y

def solve(D,T,widths,out,secs,maxrank):
 a,b,c=widths;raw=[word(u,w,a)for u,w in D];Z=[xor(word(u,w,a)for u,v,w in T if v>>j&1)for j in range(c)];B,K=bx(raw);Y=[coordinates(t,B)for t in Z];assert all(y is not None for y in Y)
 S=Cnf();F=[{j for j in ix(x)}for x in K];C=[]
 for j,y in enumerate(Y):
  X=[S.var()for _ in K];C.append([S.xor([bool(y>>i&1)]+[v for k,v in enumerate(X)if i in F[k]])for i in range(len(D))]);
 live=[S.var()for z in D];
 for i,v in enumerate(live):
  Q=[row[i]for row in C];
  for q in Q:S.cl(v,S.neg(q))
  S.cl(-v,*Q)
 atmost(S,live,maxrank);f=out.with_suffix('.xcnf');S.write(f);status='incomplete';log='';res=None
 try:
  q=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(secs),'--verb','0',str(f)],capture_output=True,text=True,timeout=secs+6);status={10:'sat',20:'unsat'}.get(q.returncode,status);log=q.stdout+q.stderr
 except subprocess.TimeoutExpired as e:log=(e.stdout or b'').decode()+'\n'
 with out.with_suffix('.log').open('x')as fp:fp.write(log)
 if status=='sat':
  V={int(x)for l in log.splitlines()if l.startswith('v ')for x in l.split()[1:]};F=lambda x:x if type(x)==bool else x in V;
  res=[(u,sum(F(C[j][i])<<j for j in range(c)),w)for i,(u,w)in enumerate(D)];res=[(u,v,w)for u,v,w in res if v];assert len(res)<=maxrank and coeff(res,a,c,b)==coeff(T,a,c,b)
 return dict(status=status,dictionary=len(D),span_rank=len(B),free_rank=len(K),scheme=res,variables=S.n,clauses=len(S.c),xor_clauses=len(S.x))

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('base',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=32);p.add_argument('--case',choices=['wu','uv','vw','all'],default='all');a=p.parse_args();S=sorted(set(next(iter(read(a.source)))));T=sorted(set(next(iter(read(a.base)))));P=sorted(set(S)&set(T));A=sorted(set(S)-set(P));B=sorted(set(T)-set(P));assert len(A)==len(B) and len(P)+len(A)==313;X=coeff(A,49,63,63);assert X==coeff(B,49,63,63);Z=[compress([z[i]for z in A+B])for i in range(3)];d=[len(D)for D,G in Z];R=[];print('packet',len(A),d,flush=True)
 for name in ['wu','uv','vw'] if a.case=='all' else [a.case]:
  i,j=map('uvw'.index,name);k=3-i-j
  if d[i]>d[j]:i,j=j,i
  X0=[tuple(cv(z[r],Z[r][1])for r in (i,k,j))for z in A];Y0=[tuple(cv(z[r],Z[r][1])for r in (i,k,j))for z in B];D0=sorted({(u,w)for u,v,w in X0+Y0});H=eliminate([word(u,w,d[i])for u,w in D0]);
  f=a.out.with_name(a.out.stem+f'-{name}.txt');
  with f.open('x')as fp:
   print(d[i],d[j],len(D0),file=fp)
   for s,t in product(range(d[i]),range(d[j])):
    q=normal(1<<(t*d[i]+s),H);print(*((q>>(64*k))&((1<<64)-1)for k in range(8)),file=fp)
  with f.open()as fp:rr=subprocess.run(['tmp/fmm_a524_small_packet_rankone_complete'],stdin=fp,capture_output=True,text=True,check=True,timeout=36)
  L=rr.stdout.splitlines();assert L[-1].startswith('DONE ');D=[tuple(map(int,x.split()))for x in L[:-1]];assert len(set(D))==len(D) and set(D)>=set(D0) and all(not normal(word(u,w,d[i]),H)for u,w in D);
  ans=solve(D,X0,[d[i],d[j],d[k]],a.out.with_name(a.out.stem+f'-{name}.json'),a.seconds,len(A)-1);ans.update(pair=name,compact=[d[i],d[k],d[j]],raw_count=len(D0),saturation=L[-1]);m=ans['scheme'];print(name,ans['status'],len(D0),len(D),ans['span_rank'],flush=True)
  if m is not None:
   Q=[]
   for z in m:
    t=[0,0,0]
    for y,r in zip(z,(i,k,j)):t[r]=xor(Z[r][0][p]for p in ix(y));
    Q.append(tuple(t))
   assert coeff(Q,49,63,63)==X;Y=P+Q;f0=a.out.with_name(a.out.stem+f'-{name}-BINARY-RANK{len(Y)}.json');
   with f0.open('x')as fp:json.dump(dict(n=[7,7,9],m=len(Y),**{c:[[zz[r]>>p&1 for p in range([49,63,63][r])]for zz in Y]for r,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n');
   ans['full_witness']=str(f0)
  R.append(ans)
  if m is not None:break
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=str(a.base),packet=len(A),modes=d,results=R,scope='Common global terms frozen. All nonzero members of the smaller factor are Gray-code enumerated to saturate each selected pair span exactly, including all rank-one atoms, not just seed dyads. Exact cardinal cover uses arbitrary opposite coefficients. Timeout and scoped span do not exclude general rank saving.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
