"""Close or realize shared contacts using a fast atlas-free shift solver."""
import collections,itertools,json,subprocess,time
from pathlib import Path
src=open('fmm_a793_three_helper_bridge_lift.py').read().split("out=[];t0=")[0];exec(src)
F=json.load(open('FMM-A828-five-helper-conditioned-contact-frontier.json'))['open']
maps=[comp([x[k]for x in base])for k in range(3)]
DD=[len(P)for Z,P in maps]
R0=[]
for J in F:
 P=[]
 for W in J['profiles']:
  K=[(V,[tuple(tuple(w)for w in k)for k,q in H])for V,H in W['remaining']]
  P.append((W['mode'],K))
 R0.append((tuple(J['helpers']),P))
known=set();tested=set();records=[];created=[];deadline=time.monotonic()+a.seconds
def result():
 closed=[];count=collections.Counter()
 for S,P in R0:
  R=[[tuple(k for k in C if k not in tested)for K,C in L if not set(C)&known]for j,L in P]
  if any(not v for v in R):closed.append(S)
  else:
   for v in R:
    for L in v:count.update(set(L))
 return closed,count
def native_seed(k,out,ori):
 line=next(l for l in out.splitlines()if l.startswith('basis '))
 shift_,*C0=line.split()[1:];shift=int(shift_)
 pair_rows=[(int(u)<<64)^int(v)for u,v in (s.split(':')for s in C0)]
 x0=coords(k[0][1],maps[0][0]);y0=coords(k[1][1],maps[ori[0]][0]);d0=DD[ori[1]]
 A1=[tuple(coords(t[j],maps[j][0])for j in ori)for t in base]
 Y=[xr(pair(v,w,d0)for v,w,u in A1 if u>>i&1)^((pair(y0,shift,d0))if x0>>i&1 else 0)for i in range(DD[0])]
 G,P=comp(pair_rows);assert P==pair_rows
 U=[0]*len(P)
 for i,y in enumerate(Y):
  t=coords(y,G);assert t is not None
  for j in bits(t):U[j]|=1<<i
 W=[]
 for q,u in zip(P,U):
  if not u:continue
  x,y=fac(q,d0);W.append((x,y,u))
 W.append((y0,shift,x0));assert len(W)==14
 X=[]
 for w in W:
  V=[0]*3
  for j,y in zip(ori,w):V[j]=xr(maps[j][1][i]for i in bits(y))
  X.append(tuple(V))
 verify(F0+X)
 out=f'FMM-A831-contact-seed-F2-313-{len(created)}.json'
 O=json.load(open(N))
 with open(out,'x')as file:
  json.dump(dict(n=O['n'],m=313,**{s:[[int(w[k]>>j&1)for j in range(D[k])]for w in F0+X]
          for k,s in enumerate('uvw')}),file,separators=(',',':'));file.write('\n')
 return dict(path=out,contact=k,shift=shift)
for batch in range(24):
 close,C=result()
 if not C or time.monotonic()>deadline:break
 k,n=C.most_common(1)[0];tested.add(k)
 if k[0][0]!=0:continue
 v=k[1][0];w=3-v;ori=(v,w,0)
 x,y=coords(k[0][1],maps[0][0]),coords(k[1][1],maps[v][0]);assert x and y
 I0=[f'{DD[v]} {DD[w]} 11 {x} {y} 14',*[' '.join(str(coords(t[j],maps[j][0]))for j in ori)for t in base]]
 f0=f'FMM-A831-many-contacts-c{batch}'
 with open(f0+'-input.txt','x')as f:f.write('\n'.join(I0)+'\n')
 print('contact',batch,k,'remaining coverage',n,flush=True)
 try:
  T=subprocess.run(['nice','-n','19','tmp/fmm_a830','-1','22'],input='\n'.join(I0)+'\n',
                  capture_output=True,text=True,timeout=25)
 except subprocess.TimeoutExpired:continue
 with open(f0+'-fast.log','x')as f:f.write(T.stdout+T.stderr)
 if T.returncode!=0:continue
 counts0=list(map(int,T.stdout.splitlines()[-1].split()[-3:]))
 assert counts0[0]+counts0[1]+counts0[2]==1<<DD[w]
 V=dict(contact=k,raw_kernel_coverage=n,counts=counts0,fast_log=f0+'-fast.log')
 if counts0[0]:
  Z=native_seed(k,T.stdout,ori);created.append(Z);V['seed']=Z
  print('verified positive local contact, new full exact seed',Z,flush=True)
 else:
  residual=[int(t.split()[1])for t in T.stdout.splitlines()if t.startswith('p ')and ' unknown 'in t]
  rankdrop=[int(t.split()[1])for t in T.stdout.splitlines()if ' unknown rankdrop' in t]
  check=[]
  for p0 in rankdrop:
   if time.monotonic()>deadline:break
   f1=f0+f'-rankdrop{p0}.log'
   with open(f1,'x')as file:
    try:
     T1=subprocess.run(['nice','-n','19','tmp/fmm_a814',str(p0),'12'],input='\n'.join(I0)+'\n',
         stdout=file,stderr=subprocess.STDOUT,text=True,timeout=14)
    except subprocess.TimeoutExpired:T1=None
   L=Path(f1).read_text()
   if T1 and T1.returncode==0 and 'FINAL no ' in L:check.append(p0)
   elif T1 and T1.returncode==0 and 'FINAL found 'in L:
    L=L.replace('basis ',f'basis {p0} ',1)
    Z=native_seed(k,L,ori);created.append(Z);V['seed']=Z
  if set(residual)==set(check):
   known.add(k);V['excluded']=True
  V['rankdrop_closed']=check
  print('result',batch,counts0,'excluded',k in known,'closed helper profiles',len(result()[0]),flush=True)
 records.append(V)
close,C=result()
assert len(close)<=len(R0)
open0=[]
for S,P in R0:
 if S in close:continue
 open0.append(dict(helpers=S,profiles=[dict(mode=j,remaining=[[K,C]for K,C in L if not set(C)&known])for j,L in P]))
with open('FMM-A831-many-contacts-atlas-free.json','x')as f:
 json.dump(dict(closed=close,open=open0,contacts=records,positive_exact_seeds=created),f,separators=(',',':'));f.write('\n')
print('additional closed',len(close),close,'remaining',len(open0),'positive new exact seeds',len(created),flush=True)
