"""Check an exact oriented constant contact via its entire one-axis shift family."""
import collections,json,subprocess
from pathlib import Path
src=open('fmm_a793_three_helper_bridge_lift.py').read().split("out=[];t0=")[0]
exec(src)
P=__import__('argparse').ArgumentParser()
# fmm_a793 parses its own flags, so configure this driver via fixed local batch labels below.
F=json.load(open('FMM-A799-unpeelable-small-helpers-and-contacts.json'))
H={tuple(tuple(x)for x in k):set(tuple(s)for s in v) for k,v in F['contacts']}
done=set(tuple(j)for j in json.load(open('FMM-A802-four-helper-fixed-contact-closed.json'))['closed'])
maps=[comp([x[k]for x in base])for k in range(3)]
dim=[len(y[1])for y in maps];assert dim==[11,9,8]
def loc(k,x):
 return coords(x,maps[k][0])
Q0=[tuple(loc(k,x)for k,x in enumerate(v))for v in base]
seeds1={}
for k,C in H.items():
 if k[0][0]!=0 or not(C-done):continue
 b=k[1][0];c=3-b;x,y=[loc(ax,z)for ax,z in k]
 d,e=dim[b],dim[c]
 Y=[xr(pair(v[b],v[c],e)for v in Q0 if v[0]>>i&1)for i in range(11)]
 z=(x&-x).bit_length()-1
 P0,_=comp([u^(Y[z] if x>>i&1 else 0)for i,u in enumerate(Y)if i!=z])
 drop=[s for s in range(1<<e)if coords(Y[z]^pair(y,s,e),P0)is not None]
 inp=[f'{d} {e} 11 {x} {y} 14',*[' '.join(map(str,[v[b],v[c],v[0]]))for v in Q0]]
 seeds1[k]=dict(contact=k,helpers=sorted(C-done),drop=drop,shift_count=1<<e,input=inp)
wins=[];results=[];tried=set()
root=Path('FMM-A803-four-helper-shift-contacts')
for rr in range(3):
 C=[v for k,v in seeds1.items()if k not in tried and any(tuple(s)not in done for s in v['helpers'])]
 if not C:break
 V=min(C,key=lambda v:(len(v['drop']),v['shift_count'],-sum(s not in done for s in v['helpers']),v['contact']))
 K=V['contact'];tried.add(K)
 f=Path(f'{root}-candidate{rr}.log')
 print('start',rr,K,'helper sets',V['helpers'],'rankdrops',V['drop'],flush=True)
 with open(f,'x')as file:
  try:
   Z=subprocess.run(['nice','-n','19','tmp/fmm_a795','-1','35'],input='\n'.join(V['input'])+'\n',
                  stdout=file,text=True,timeout=39)
  except subprocess.TimeoutExpired:Z=None
 with f.open()as file:L=file.read().splitlines()
 F0=[list(map(int,l.split()[2:]))for l in L if l.startswith('FINAL counts')]
 V['result_log']=str(f);V['final']=F0[-1]if F0 else None
 if F0 and F0[-1]==[0,V['shift_count'],0]:
  V['status']='excluded';S=set(V['helpers']);done|=S;wins.extend(S)
 else:V['status']='unresolved'
 print('finish',rr,V['status'],V['final'],flush=True)
 results.append(V)
with open(f'{root}-result.json','x')as f:
 json.dump(dict(results=results,closed=sorted(set(wins)),next_priority=sorted(
   [v for k,v in seeds1.items()if k not in tried and any(s not in done for s in v['helpers'])],
   key=lambda v:(len(v['drop']),v['shift_count'],-len(v['helpers']),v['contact']))),f,indent=2);f.write('\n')
