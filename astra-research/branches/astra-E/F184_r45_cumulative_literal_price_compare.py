"""Reprice exact literal independent-row moves vs pinned cap96 R45 catalogue."""
from pathlib import Path
from collections import Counter
import json
from F107_no_transfer_p7_r25_complete_AB import table
from F175_r45_independent_receiver_atlas import p

def run():
 J=json.loads((p/'F175-R45-INDEPENDENT-RECEIVER-ATLAS-r564.json').read_text())
 db=table();D=[];X0=json.loads((p/'F151-EXTENDED-CUMULATIVE-PORTFOLIO-cap96.json').read_text())
 print('loaded',J['total'],'catalogue',len(db),list(X0),flush=True)
 prior={tuple(z['actual_shape']):int(z['rank']) for z in X0['results']}
 visited=Counter();pin={}
 for rec in J['records']:
    n=len(rec['cut']);sz=rec['sizes']
    for i,c in enumerate(rec['moves']):
      v=c['after'];u=c['before']
      for a,b in [(6,24),(6,21),(6,18),(6,22),(6,23),(5,24),(5,22),(5,20),(4,24),(6,20)]:
       for lo in range(14):
        for hi in range(1,14):
         sh=(2*a,4*b,7*lo+n*hi)
         if sh[2]>96:break
         P=lambda k,j: db[tuple(sorted((a,b,k*lo+j*hi)))] if k*lo+j*hi else 0
         x=sum(P(k,j)for k,j in zip(sz,v,strict=True));y=sum(P(k,j)for k,j in zip(sz,u,strict=True))
         if x>=y:continue
         visited[sh]+=1
         if x<pin.get(sh,{}).get('rank',10**9):
            c0=prior.get(sh)
            pin[sh]=dict(shape=sh,rank=x,before=y,literal_cut=rec['cut'],sizes=sz,leaf_params=(a,b,lo,hi),move=i,prior_f151=c0,proposal_delta=c0-x if c0 is not None else None)
 for sh in [(12,96,82),(12,84,78),(12,72,80),(12,88,84)]:
   print('tracked',sh,pin.get(sh),flush=True)
 for sh,z in pin.items():
   if 'proposal_delta' in z and z['proposal_delta'] is not None and z['proposal_delta']>0:D.append(z)
 D.sort(key=lambda z:-z['proposal_delta'])
 for w in D[:10]:print('candidates', {k:v for k,v in w.items()if k!='sizes'},flush=True)
 O=dict(records=J['total'],scope='Exact F175 literal linear move profiles with sampled uniform (a,b) and bounded C widths, repriced at same cap96. Against F151 explicit result list only where available, not an all-gauge optimum or new physical claim.',improved_measured_f151=D,pin={str(k):w for k,w in pin.items()if k in prior or k==(12,96,82)})
 (p/'F184-R45-INDEPENDENT-RECEIVER-ATLAS-REPRICE.json').write_text(json.dumps(O,indent=2)+chr(10))
if __name__=='__main__':run()
