"""Reuse all forced constant contacts, testing the V-W ones directly and ranking others."""
import collections,itertools,json,sys,subprocess
s=open('fmm_a818_kernel_conditioned_constant_contacts.py').read().split('R0=[]')[0];exec(s)
F=json.load(open('FMM-A824-kernel-support-corner.json'))['result']['open']
Q={tuple(r['helpers']):r for r in json.load(open('FMM-A821-width5-full-kernel-frontier.json'))['result']['open']}
# Physical contact exclusions certified in prior branches (matching only exact identical pair).
kn.update(tuple(tuple(x)for x in q['dyad'])for j,q in enumerate(json.load(open('FMM-A825-five-helper-unique-contacts-meta.json')))
          if open(f'FMM-A825-five-helper-unique-contact-c{j}-summary.log').read().rstrip().endswith('FINAL counts 0 256 0'))
kn.add(tuple(tuple(x)for x in json.load(open('FMM-A825-five-helper-unique-contacts-meta.json'))[0]['dyad']))
kn.update(tuple(tuple(x)for x in q['contact'])for q in [{'contact':[[1,432627588960092160],[2,36028815272583168]]},
                                                      {'contact':[[0,140746129014808],[1,432627588960092160]]}])
M0=[[A[k][i]for i in I]for k in range(3)]
def coords_map(V):
 B0={};d=0
 for x in V:
  p=0
  while x:
   z=x.bit_length()-1
   if z not in B0:B0[z]=(x,p^(1<<d));d+=1;break
   u,q=B0[z];x^=u;p^=q
 def project(x):
  p=0
  while x:
   z=x.bit_length()-1;u,q=B0[z];x^=u;p^=q
  return p
 return project
M=[coords_map(V)for V in M0]
local=[[M[k](A[k][i])for k in range(3)]for i in I]
ledger=[];contacts=collections.Counter()
for R0 in F:
 S=R0['helpers'];P=[]
 for L in R0['profiles']:
  q=next(r for r in Q[tuple(S)]['profiles']if r['axis_sacrifice']==L['mode'])
  LJ=[]
  for K in L['kept']:
   C0=find(S,q,K)
   this_contacts=[k for k,w in C0]
   contacts.update(this_contacts)
   LJ.append([K,C0])
  P.append(dict(mode=L['mode'],kernels=LJ))
 ledger.append(dict(helpers=S,profiles=P))
proof=[]
for k,n in contacts.most_common():
 if k in kn or [x[0]for x in k]!=[1,2]:continue
 (_,u),(_,v)=k;u,v=M[1](u),M[2](v)
 # A contact already in the target cannot be ruled out via the auxiliary rank test.
 YY=[xr(dyad(w,z,8)for q,w,z in local if q>>i&1)for i in range(11)]
 if not R(dyad(u,v,8),basis(YY)):continue
 inp=[f'9 8 11 {u} {v} {u} 14',*[' '.join(map(str,[y,z,x]))for x,y,z in local]]
 T=subprocess.run(['nice','-n','19','tmp/fmm_a794','0','15'],input='\n'.join(inp)+'\n',text=True,
                  capture_output=True,timeout=18)
 assert T.returncode==0
 ok=T.stdout.rstrip().endswith('FINAL counts 0 1 0')
 if ok:kn.add(k)
 proof.append(dict(contact=k,excluded=ok,results=T.stdout,input=inp))
 print(k,n,ok,T.stdout.splitlines()[0],flush=True)
closed=[];open0=[];nx=collections.Counter()
for P in ledger:
 is_closed=False;S=P['helpers'];Q=[]
 for W in P['profiles']:
  T=[];L=[]
  for K,C0 in W['kernels']:
   K0=[k for k,w in C0 if k in kn]
   if K0:L.append([K,K0[0]])
   else:
    T.append([K,C0]);nx.update(k for k,w in C0)
  Q.append(dict(mode=W['mode'],closed=L,remaining=T))
  if not T:is_closed=True;break
 (closed if is_closed else open0).append(dict(helpers=S,profiles=Q))
print('exact new closures',len(closed),[p['helpers']for p in closed],flush=True)
print('remaining',len(open0),'frequent paired targets',nx.most_common(10),flush=True)
with open('FMM-A828-five-helper-conditioned-contact-frontier.json','x')as f:
 json.dump(dict(packet=I,closed=closed,open=open0,proof=proof,
   residual_contacts=[[k,v]for k,v in nx.most_common()]),f,separators=(',',':'));f.write('\n')
